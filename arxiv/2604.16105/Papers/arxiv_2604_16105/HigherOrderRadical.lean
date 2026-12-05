module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.HigherOrderLeftFactorization
public import Papers.arxiv_2604_16105.RadicalDecoding
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial

import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2604_16105.PolynomialRadicals

/-!
# Higher-Order Radical Decoding (Subsection 6.2 and Algorithm 7)

This module formalizes Subsection 6.2 (`\label{subsec:ordermrad}`, lines 1621–1651) of Eimear
Byrne, Alain Couvreur, and Lucien François, *"Decoding Algorithms for Tensor Codes"*
(`arXiv:2604.16105v1`), building on `HigherOrderLeftFactorization` and `RadicalDecoding`:

1. **Multilinear Radicals and Higher-Order Corollary 3.18 (line 1622)**:
   - The $t$-th radical `higherRadical` ($\mathfrak{Rad}_t(f)$) of an $F$-multilinear map
     $f : L^m \to L$.
   - Radical dimension bound `finrank_higherRadical_le_qDegCoord`:
     $\dim_F \mathfrak{Rad}_t(\mathrm{ev}(P)) \le q\text{-}\deg_t(P)$ when $P \ne 0$ and every
     partial $q$-degree of $P$ is $< n$.

2. **Problem 6.4 (`\label{pb:LinearisedproblemHOT}`, Equation (22))**:
   - Solution predicate `IsHigherRadicalProbSol` and quotient characterization
     `isHigherRadicalProbSol_iff_quot` in terms of `compMulti` and `subspaceUXBullet`.

3. **Interpolation Existence, Theorem 6.5, and Corollary 6.6 (Equation (23))**:
   - Existence of a non-zero annihilating linearised $q$-polynomial of $q$-degree
     $w_{\mathrm{fs}_{m+1}}(E)$ (`exists_nonzero_annihilating_linearizedPoly_array`) and
     interpolation solution (`exists_nonzero_higherRadical_sol_of_fibreWeight_le`, line 1631).
   - Theorem 6.5 (`higherRadicalCriterion`), minimal slice
     weight `higherMinSliceWeight`, combined weight `higherSumSliceWeight`
     ($w_{\Sigma\mathrm{ss}}(E) = w_{\mathrm{fs}_{m+1}}(E) + \min_j w_{\mathrm{ss}_j}(E)$), and
     Corollary 6.6 (`decodingConditionHigherRadical`, Equation (23)).

4. **Higher-Order Radical Decoders and Algorithm 7**:
   - Fixed-weight decoder `algHigherRadicalDecWithWeight` and its soundness
     `algHigherRadicalDecWithWeight_eq_some`.
   - Minimal-$q$-degree equivalence `exists_nonzero_higherRadicalProbSol_iff`,
     `compMulti_eq_of_minimal_deg`, and Algorithm 7 (`algHigherRadicalDec`,
     `algHigherRadicalDec_eq_some`, `algHigherRadicalDec_eq_none_witness`) using
     `algHigherLeftFactor`.

## Main declarations

- `Papers.arxiv_2604_16105.higherRadical`,
  `Papers.arxiv_2604_16105.finrank_higherRadical_le_qDegCoord`
- `Papers.arxiv_2604_16105.IsHigherRadicalProbSol`,
  `Papers.arxiv_2604_16105.isHigherRadicalProbSol_iff_quot`
- `Papers.arxiv_2604_16105.exists_nonzero_annihilating_linearizedPoly_array`,
  `Papers.arxiv_2604_16105.exists_nonzero_higherRadical_sol_of_fibreWeight_le`
- `Papers.arxiv_2604_16105.higherRadicalCriterion`,
  `Papers.arxiv_2604_16105.higherMinSliceWeight`,
  `Papers.arxiv_2604_16105.higherSumSliceWeight`,
  `Papers.arxiv_2604_16105.decodingConditionHigherRadical`
- `Papers.arxiv_2604_16105.algHigherRadicalDecWithWeight`,
  `Papers.arxiv_2604_16105.algHigherRadicalDecWithWeight_eq_some`,
  `Papers.arxiv_2604_16105.exists_nonzero_higherRadicalProbSol_iff`,
  `Papers.arxiv_2604_16105.algHigherRadicalDec`,
  `Papers.arxiv_2604_16105.algHigherRadicalDec_eq_some`,
  `Papers.arxiv_2604_16105.algHigherRadicalDec_eq_none_witness`

## Source correspondence

- Subsection 6.2 (`\label{subsec:ordermrad}`, lines 1621–1651): `higherRadical`, Problem 6.4
  (`\label{pb:LinearisedproblemHOT}`, Equation (22)), line 1631 existence, Theorem 6.5,
  Corollary 6.6 (Equation (23)), and Algorithm 7.

## Formalization Notes

None (minor notation typos at line 1631 $\mathscr{M}_{q,\mathbb{F}_{q^n}}[X_1, \dots, X_m]$ /
Problem 4.7, line 1646 $w_{\mathrm{fs}_3}$ for $w_{\mathrm{fs}_{m+1}}$, and line 1650
$\prod_{j=1}^m \llbracket 0, \mu_j \rrbracket$ / $N(X, Y)$ in the context $\mathcal{S} =
\llbracket 0, \mu \rrbracket^m$ of Theorem 6.5 and Corollary 6.6 are silently normalized).
-/

public section

namespace Papers.arxiv_2604_16105

/-! ### Multilinear Radicals and Higher-Order Corollary 3.18 -/

section HigherRadicals

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The $t$-th radical $\mathfrak{Rad}_t(f) \le L$ of an $F$-multilinear map
$f : L^m \to L$, consisting of all $x \in L$ annihilating $f$ for every assignment of the
remaining coordinates (line 1622). -/
def higherRadical {m : ℕ} (t : Fin m)
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m ↦ L) L) : Submodule F L where
  carrier := {x : L | ∀ y : Fin m → L, y t = x → f y = 0}
  zero_mem' _ hy := f.map_coord_zero t hy
  add_mem' {x₁ x₂} h₁ h₂ y hy := by
    classical
    have hupd : Function.update y t (x₁ + x₂) = y := by
      rw [← hy, Function.update_eq_self]
    rw [← hupd, f.map_update_add, h₁ (Function.update y t x₁) (Function.update_self t x₁ y),
      h₂ (Function.update y t x₂) (Function.update_self t x₂ y), add_zero]
  smul_mem' c {x} hx y hy := by
    classical
    have hupd : Function.update y t (c • x) = y := by
      rw [← hy, Function.update_eq_self]
    rw [← hupd, f.map_update_smul, hx (Function.update y t x) (Function.update_self t x y),
      smul_zero]

theorem higherRadical_def {m : ℕ} (t : Fin m)
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m ↦ L) L) :
    higherRadical t f = {
      carrier := {x : L | ∀ y : Fin m → L, y t = x → f y = 0}
      zero_mem' := fun _ hy ↦ f.map_coord_zero t hy
      add_mem' := fun {x₁ x₂} h₁ h₂ y hy ↦ by
        classical
        have hupd : Function.update y t (x₁ + x₂) = y := by
          rw [← hy, Function.update_eq_self]
        rw [← hupd, f.map_update_add, h₁ _ (Function.update_self t x₁ y),
          h₂ _ (Function.update_self t x₂ y), add_zero]
      smul_mem' := fun c {x} hx y hy ↦ by
        classical
        have hupd : Function.update y t (c • x) = y := by
          rw [← hy, Function.update_eq_self]
        rw [← hupd, f.map_update_smul, hx _ (Function.update_self t x y), smul_zero] } := by rfl

@[simp, grind =] lemma mem_higherRadical {m : ℕ} (t : Fin m)
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m ↦ L) L) (x : L) :
    x ∈ higherRadical t f ↔ ∀ y : Fin m → L, y t = x → f y = 0 := Iff.rfl

lemma mem_higherRadical_iff_insertCoord {m : ℕ} (t : Fin m)
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m ↦ L) L) (x : L) :
    x ∈ higherRadical t f ↔ ∀ p : Fin (m - 1) → L, f (insertCoord t x p) = 0 := by
  rw [mem_higherRadical]
  refine ⟨fun h p ↦ h (insertCoord t x p) (insertCoord_self t x p), fun h y hy ↦ ?_⟩
  have heq : insertCoord t x (deleteCoord t y) = y := by
    rw [← hy]
    exact insertCoord_deleteCoord t y
  rw [← heq]
  exact h (deleteCoord t y)

private lemma multilinear_insertCoord_eq_zero_of_basis {m n : ℕ}
    (α : Module.Basis (Fin n) F L) (f : MultilinearMap (RingHom.id F) (fun _ : Fin m ↦ L) L)
    (t : Fin m) {x : L}
    (hbasis : ∀ p : Fin (m - 1) → Fin n, f (insertCoord t x (fun a ↦ α (p a))) = 0) :
    ∀ y : Fin (m - 1) → L, f (insertCoord t x y) = 0 := by
  classical
  have hind : ∀ k : ℕ, k ≤ m - 1 → ∀ z : Fin (m - 1) → L,
      (∀ a : Fin (m - 1), k ≤ a.1 → ∃ i : Fin n, z a = α i) →
      f (insertCoord t x z) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      choose p hp using fun a : Fin (m - 1) ↦ hz a (Nat.zero_le a.1)
      have hz_eq : z = fun a ↦ α (p a) := funext hp
      rw [hz_eq]
      exact hbasis p
    | succ k ih =>
      intro hk z hz
      let a₀ : Fin (m - 1) := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk⟩
      have hupd_sum :
          Function.update z a₀ (∑ i : Fin n, α.repr (z a₀) i • α i) = z := by
        rw [α.sum_repr (z a₀), Function.update_eq_self]
      have hinsert_upd : ∀ w : L,
          insertCoord t x (Function.update z a₀ w) =
            Function.update (insertCoord t x z) (skipCoord t a₀) w := fun w ↦ by
        ext j
        by_cases hj : j = skipCoord t a₀
        · rw [hj, insertCoord_skipCoord, Function.update_self, Function.update_self]
        · by_cases hjt : j = t
          · rw [hjt, insertCoord_self, Function.update_of_ne (skipCoord_ne t a₀).symm,
              insertCoord_self]
          · obtain ⟨b, rfl⟩ := exists_skipCoord_of_ne hjt
            have hba : b ≠ a₀ := fun h ↦ hj (congrArg (skipCoord t) h)
            simp [insertCoord_skipCoord, Function.update_of_ne hba, Function.update_of_ne hj]
      rw [← hupd_sum, hinsert_upd, f.map_update_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [f.map_update_smul, ← hinsert_upd, ih (Nat.le_of_succ_le hk)]
      · simp
      · intro a ha
        by_cases ha0 : a = a₀
        · rw [ha0, Function.update_self]
          exact ⟨i, rfl⟩
        · have hne : a.1 ≠ k := fun h ↦ ha0 (Fin.ext h)
          have hge : k + 1 ≤ a.1 := by omega
          simpa [Function.update_of_ne ha0] using hz a hge
  exact fun y ↦ hind (m - 1) le_rfl y fun a ha ↦ absurd ha (not_le_of_gt a.isLt)

private lemma finsupp_sum_apply_multi {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom (M := M) a) f s

variable [Fintype F]

/-- **Higher-order Corollary 3.18**:
For a non-zero multilinearised $q$-polynomial $P \in \mathscr{M}_{q, L}[X_1, \dots, X_m]$ whose
partial $q$-degrees all satisfy $s_j < n$, the $t$-th radical of $\mathrm{ev}(P)$ has
$F$-dimension at most $q\text{-}\deg_t(P)$. -/
theorem finrank_higherRadical_le_qDegCoord {m n : ℕ}
    (α : Module.Basis (Fin n) F L) (t : Fin m) {P : MultilinearizedPoly m L}
    (hP : P ≠ 0) (hdeg : ∀ s ∈ P.support, ∀ j : Fin m, s j < n) :
    Module.finrank F (higherRadical t (evalMultilinearMap F P)) ≤ qDegCoord t P := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  rcases Finsupp.support_nonempty_iff.mpr hP with ⟨s₀, hs₀⟩
  have : NeZero n := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le (s₀ t)) (hdeg s₀ hs₀ t))⟩
  have hex : ∃ i₀ : Fin m → Fin n, evalMultilinear F P (fun j ↦ α (i₀ j)) ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hP (eq_zero_of_evalMultilinear_eq_zero α hdeg h0)
  obtain ⟨i₀, hi₀⟩ := hex
  let p₀ : Fin (m - 1) → L := fun a ↦ α (i₀ (skipCoord t a))
  let V : LinearizedPoly L := ∑ s ∈ P.support, Finsupp.single (s t)
    (P s * ∏ a : Fin (m - 1), p₀ a ^ (Fintype.card F ^ s (skipCoord t a)))
  have hV_eval : ∀ x : L,
      evalUniLinearMap F V x = evalMultilinear F P (insertCoord t x p₀) := fun x ↦ by
    rw [evalUniLinearMap_apply, evalMultilinear_apply]
    have hV_supp : V.support ⊆ P.support.image (fun s ↦ s t) := by
      intro ℓ hℓ
      by_contra hnot
      apply Finsupp.mem_support_iff.mp hℓ
      dsimp only [V]
      rw [finsupp_sum_apply_multi]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finsupp.single_apply, ite_eq_right_iff]
      intro hEq
      exact False.elim (hnot (Finset.mem_image.mpr ⟨s, hs, hEq⟩))
    rw [Finset.sum_subset hV_supp (fun ℓ _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
    have hV_val : ∀ ℓ : ℕ, V ℓ = ∑ s ∈ P.support, if s t = ℓ then
        P s * ∏ a : Fin (m - 1), p₀ a ^ (Fintype.card F ^ s (skipCoord t a)) else 0 := fun ℓ ↦ by
      dsimp only [V]
      rw [finsupp_sum_apply_multi]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Finsupp.single_apply, eq_comm]
    simp_rw [hV_val, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have himg : s t ∈ P.support.image (fun s' ↦ s' t) := Finset.mem_image.mpr ⟨s, hs, rfl⟩
    rw [Finset.sum_eq_single (s t)]
    · simp only [↓reduceIte]
      rw [prod_insertCoord t x p₀ (fun k z ↦ z ^ (Fintype.card F ^ s k))]
      ring
    · intro ℓ _ hne
      simp [hne.symm]
    · intro hnot
      exact (hnot himg).elim
  have hV_ne : V ≠ 0 := by
    intro hV0
    apply hi₀
    have hp₀ : p₀ = deleteCoord t (fun j ↦ α (i₀ j)) :=
      funext fun a ↦ (deleteCoord_apply t (fun j ↦ α (i₀ j)) a).symm
    have heq : insertCoord t (α (i₀ t)) p₀ = fun j ↦ α (i₀ j) := by
      rw [hp₀]
      exact insertCoord_deleteCoord t (fun j ↦ α (i₀ j))
    have h0 := hV_eval (α (i₀ t))
    rw [hV0, evalUniLinearMap_zero, LinearMap.zero_apply, heq] at h0
    exact h0.symm
  have hqdeg : qDeg V ≤ qDegCoord t P := by
    rw [qDeg_def, qDegCoord_def, Finset.sup_le_iff]
    intro ℓ hℓ
    have hex_s : ∃ s ∈ P.support, s t = ℓ := by
      by_contra hnot
      push Not at hnot
      apply Finsupp.mem_support_iff.mp hℓ
      dsimp only [V]
      rw [finsupp_sum_apply_multi]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finsupp.single_apply, ite_eq_right_iff]
      intro hEq
      exact False.elim (hnot s hs hEq)
    obtain ⟨s, hs, rfl⟩ := hex_s
    exact Finset.le_sup (f := fun s' : Fin m → ℕ ↦ s' t) hs
  have hsub : higherRadical t (evalMultilinearMap F P) ≤
      LinearMap.ker (evalUniLinearMap F V) := by
    intro x hx
    rw [LinearMap.mem_ker, hV_eval x, evalMultilinear_eq_evalMultilinearMap]
    exact (mem_higherRadical_iff_insertCoord t (evalMultilinearMap F P) x).mp hx p₀
  exact le_trans (Submodule.finrank_mono hsub)
    (le_trans (finrank_ker_evalUniLinearMap_le_qDeg V hV_ne) hqdeg)

end HigherRadicals

/-! ### Problem 6.4 (`\label{pb:LinearisedproblemHOT}`, Equation (22)) -/

section Problem6_3

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

variable (F) in
/-- **Problem 6.4 (`\label{pb:LinearisedproblemHOT}`, Equation (22))**:
A pair $(V(Z), N(X_1, \dots, X_m)) \in \mathscr{M}_{q, L}[Z] \times
\mathscr{M}_{q, L}[X_1, \dots, X_m]$ solves Equation (22) for $(\mathcal{S}, t, R)$ if
$q\text{-}\deg V \le t$, $\mathrm{Supp}(N) \subseteq \mathcal{S} + \llbracket 0, t \rrbracket$,
and $V(R[i]) = N(\alpha_{i_1}, \dots, \alpha_{i_m})$ for all $i \in (\mathrm{Fin}\,n)^m$. -/
def IsHigherRadicalProbSol {m n : ℕ}
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin m → Fin n)) (t : ℕ)
    (R : ArrayM m n L) (V : LinearizedPoly L) (N : MultilinearizedPoly m L) : Prop :=
  V.support ⊆ Finset.Iic t ∧
    N.support ⊆ diagSetAddHigher (embedNatHigher S) (Finset.Iic t) ∧
    ∀ i : Fin m → Fin n, evalUniLinearMap F V (R i) = evalMultilinear F N (fun j ↦ α (i j))

theorem isHigherRadicalProbSol_def {m n : ℕ}
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin m → Fin n)) (t : ℕ)
    (R : ArrayM m n L) (V : LinearizedPoly L) (N : MultilinearizedPoly m L) :
    IsHigherRadicalProbSol F α S t R V N =
      (V.support ⊆ Finset.Iic t ∧
        N.support ⊆ diagSetAddHigher (embedNatHigher S) (Finset.Iic t) ∧
        ∀ i : Fin m → Fin n,
          evalUniLinearMap F V (R i) = evalMultilinear F N (fun j ↦ α (i j))) := by rfl

/-- Quotient formulation of Problem 6.4: if $P \in \mathscr{M}_{q, L}[X_1, \dots, X_m]$
represents $\mathrm{ev}^{-1}(R)$, then $(V, N)$ satisfies Equation (22) iff
$V \circ P - N \in U_{X_\bullet}$. -/
theorem isHigherRadicalProbSol_iff_quot {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin m → Fin n)) (t : ℕ)
    {R : ArrayM m n L} {P : MultilinearizedPoly m L}
    (hP : quotEvalEquivHigher α (Submodule.Quotient.mk P) = R)
    (V : LinearizedPoly L) (N : MultilinearizedPoly m L) :
    IsHigherRadicalProbSol F α S t R V N ↔
      V.support ⊆ Finset.Iic t ∧
        N.support ⊆ diagSetAddHigher (embedNatHigher S) (Finset.Iic t) ∧
        compMulti F V P - N ∈ subspaceUXBullet L m n := by
  have hP_eval : ∀ i : Fin m → Fin n, evalMultilinear F P (fun j ↦ α (i j)) = R i := by
    intro i
    rw [← quotEvalEquivHigher_mk_apply α P i, hP]
  have heq : (∀ i : Fin m → Fin n,
        evalUniLinearMap F V (R i) = evalMultilinear F N (fun j ↦ α (i j))) ↔
      compMulti F V P - N ∈ subspaceUXBullet L m n := by
    have hsub : (compMulti F V P - N ∈ subspaceUXBullet L m n) ↔
        (Submodule.Quotient.mk (compMulti F V P) :
          MultilinearizedPoly m L ⧸ subspaceUXBullet L m n) = Submodule.Quotient.mk N := by
      rw [← Submodule.Quotient.eq, eq_comm]
    rw [hsub]
    constructor
    · intro h
      apply (quotEvalEquivHigher α).injective
      ext i
      rw [quotEvalEquivHigher_mk_apply, quotEvalEquivHigher_mk_apply, evalMultilinear_compMulti,
        hP_eval i, h i]
    · intro h i
      have hmat := congr_arg (fun q ↦ quotEvalEquivHigher α q i) h
      rw [quotEvalEquivHigher_mk_apply, quotEvalEquivHigher_mk_apply, evalMultilinear_compMulti]
        at hmat
      rw [hP_eval i] at hmat
      exact hmat
  rw [isHigherRadicalProbSol_def, heq]

end Problem6_3

/-! ### Interpolation Existence, Theorem 6.5, and Corollary 6.6 -/

section HigherRadicalCriterion

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

private lemma evalUniLinearMap_polyToLinearizedPoly_aux {P : Polynomial L}
    (hP : P.IsQLinearized (Fintype.card F)) (z : L) :
    evalUniLinearMap F (polyToLinearizedPoly F P) z = P.eval z := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  rw [evalUniLinearMap_apply, Polynomial.eval_eq_sum]
  have hsupp_V : (polyToLinearizedPoly F P).support ⊆ Finset.range (P.natDegree + 1) := by
    rw [polyToLinearizedPoly_def]
    exact Finsupp.support_onFinset_subset
  rw [Finset.sum_subset hsupp_V (fun ℓ _ hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
  have hinj : Function.Injective (fun ℓ : ℕ ↦ q ^ ℓ) := Nat.pow_right_injective hq
  have himg :
      (∑ ℓ ∈ Finset.range (P.natDegree + 1),
        polyToLinearizedPoly F P ℓ * z ^ (q ^ ℓ)) =
      ∑ m ∈ (Finset.range (P.natDegree + 1)).image (fun ℓ ↦ q ^ ℓ),
        P.coeff m * z ^ m := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [polyToLinearizedPoly_apply]
  rw [himg]
  have hsupp_P : P.support ⊆ (Finset.range (P.natDegree + 1)).image (fun ℓ ↦ q ^ ℓ) := by
    intro m hm
    obtain ⟨ℓ, rfl⟩ := hP m (Polynomial.mem_support_iff.mp hm)
    refine Finset.mem_image.mpr ⟨ℓ, Finset.mem_range.mpr ?_, rfl⟩
    have hlt : ℓ < q ^ ℓ := Nat.lt_pow_self hq
    have hle : q ^ ℓ ≤ P.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hm)
    omega
  symm
  exact Finset.sum_subset hsupp_P (fun m _ hm ↦ by
    simp only [Polynomial.notMem_support_iff.mp hm, zero_mul])

/-- Existence of a non-zero linearised $q$-polynomial $V(Z)$ of $q$-degree equal to
$w_{\mathrm{fs}_{m+1}}(E)$ vanishing on every entry of $E \in L^{n^{\times m}}$. -/
theorem exists_nonzero_annihilating_linearizedPoly_array {m n : ℕ} (E : ArrayM m n L) :
    ∃ V : LinearizedPoly L, V ≠ 0 ∧ V.support ⊆ Finset.Iic (higherFibreWeight F E) ∧
      qDeg V = higherFibreWeight F E ∧
      ∀ i : Fin m → Fin n, evalUniLinearMap F V (E i) = 0 := by
  let W : Submodule F L := higherEntrySpan F E
  have _ : Module.Finite F (Submodule.span F (Set.range E)) :=
    Module.Finite.span_of_finite F (Set.finite_range E)
  have _ : Module.Finite F W :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ (higherEntrySpan_def F E)).symm
  let P : Polynomial L := W.subspacePolynomial
  have hP_lin : P.IsQLinearized (Fintype.card F) := by
    rw [← Nat.card_eq_fintype_card]
    exact Submodule.isQLinearized_subspacePolynomial W
  have hP_deg : P.natDegree = Fintype.card F ^ higherFibreWeight F E := by
    dsimp only [P]
    rw [Submodule.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, higherFibreWeight_def]
  let V : LinearizedPoly L := polyToLinearizedPoly F P
  have hV_supp : V.support ⊆ Finset.Iic (higherFibreWeight F E) := by
    intro ℓ hℓ
    rw [Finset.mem_Iic]
    have hcoeff : P.coeff (Fintype.card F ^ ℓ) ≠ 0 := by
      simpa [V, polyToLinearizedPoly_apply] using Finsupp.mem_support_iff.mp hℓ
    have hle : Fintype.card F ^ ℓ ≤ Fintype.card F ^ higherFibreWeight F E := by
      rw [← hP_deg]
      exact Polynomial.le_natDegree_of_ne_zero hcoeff
    exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hle
  have hV_top : higherFibreWeight F E ∈ V.support := by
    rw [Finsupp.mem_support_iff, polyToLinearizedPoly_apply, ← hP_deg]
    have hlead : P.coeff P.natDegree = 1 := (Submodule.monic_subspacePolynomial W).leadingCoeff
    rw [hlead]
    exact one_ne_zero
  have hV_ne : V ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨higherFibreWeight F E, hV_top⟩
  have hV_qDeg : qDeg V = higherFibreWeight F E := by
    rw [qDeg_def]
    exact le_antisymm
      (Finset.sup_le fun ℓ hℓ ↦ Finset.mem_Iic.mp (hV_supp hℓ))
      (Finset.le_sup (f := id) hV_top)
  refine ⟨V, hV_ne, hV_supp, hV_qDeg, fun i ↦ ?_⟩
  rw [evalUniLinearMap_polyToLinearizedPoly_aux hP_lin]
  refine (Submodule.eval_subspacePolynomial_eq_zero_iff W).mpr ?_
  dsimp only [W]
  rw [higherEntrySpan_def]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- **Subsection 6.2 (line 1631)**: Whenever $w_{\mathrm{fs}_{m+1}}(E) \le t$ and $R = C + E$
for $C = \mathrm{ev}_\alpha(f)$, $(V, V \circ f)$ is a non-zero solution of Problem 6.4. -/
theorem exists_nonzero_higherRadical_sol_of_fibreWeight_le {m n : ℕ}
    (α : Module.Basis (Fin n) F L) {S : Finset (Fin m → Fin n)} {t : ℕ}
    {f : MultilinearizedPoly m L} (hf : f.support ⊆ embedNatHigher S)
    {E : ArrayM m n L} (hwt : higherFibreWeight F E ≤ t) :
    ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly m L,
      V ≠ 0 ∧ IsHigherRadicalProbSol F α S t
        ((fun i : Fin m → Fin n ↦ evalMultilinear F f (fun j ↦ α (i j))) + E) V N := by
  obtain ⟨V, hV_ne, hV_supp, _, hV_van⟩ :=
    exists_nonzero_annihilating_linearizedPoly_array (F := F) E
  have hV_Iic : V.support ⊆ Finset.Iic t := fun ℓ hℓ ↦
    Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp (hV_supp hℓ)) hwt)
  refine ⟨V, compMulti F V f, hV_ne, hV_Iic, supp_compMulti_subset hV_Iic hf, fun i ↦ ?_⟩
  simp only [Pi.add_apply, map_add, hV_van i, add_zero, evalMultilinear_compMulti]

/-- **Theorem 6.5 (`\label{thm:RadicalCriterionHOT}`, lines 1639–1641)**:
Let $\mu \in \llbracket 0, n - 2 \rrbracket$, $\mathcal{S} = \llbracket 0, \mu \rrbracket^m$,
$f \in \mathcal{C}(\mathcal{S})$ with $C = \mathrm{ev}_\alpha(f)$, and $R = C + E$. If
$\Theta \le n - \mu - 1$ and $\min_{j \in \mathrm{Fin}\,m} w_{\mathrm{ss}_j}(E) \le \Theta$,
then any solution $(V, N)$ of Problem 6.4 with $t = n - \mu - 1 - \Theta$ satisfies
$V \circ f = N$. -/
theorem higherRadicalCriterion {m n μ Θ : ℕ} (hμ : μ + 1 < n) (hΘ : Θ ≤ n - μ - 1)
    (α : Module.Basis (Fin n) F L) {f : MultilinearizedPoly m L}
    (hf : f.support ⊆ embedNatHigher (boxSupport (n := n) (fun _ : Fin m ↦ μ)))
    {E : ArrayM m n L} (hmin : ∃ j₀ : Fin m, higherSliceWeight j₀ F E ≤ Θ)
    {V : LinearizedPoly L} {N : MultilinearizedPoly m L}
    (hsol : IsHigherRadicalProbSol F α (boxSupport (n := n) (fun _ : Fin m ↦ μ))
      (n - μ - 1 - Θ) ((fun i : Fin m → Fin n ↦ evalMultilinear F f (fun j ↦ α (i j))) + E)
      V N) :
    compMulti F V f = N := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hfinL : Module.finrank F L = n := by
    rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
  set t : ℕ := n - μ - 1 - Θ
  set S : Finset (Fin m → Fin n) := boxSupport (n := n) (fun _ : Fin m ↦ μ)
  set C : ArrayM m n L := fun i ↦ evalMultilinear F f (fun j ↦ α (i j))
  rcases hsol with ⟨hV, hN, heval⟩
  let D : MultilinearizedPoly m L := compMulti F V f - N
  by_contra hne
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
  have hD_supp : D.support ⊆ diagSetAddHigher (embedNatHigher S) (Finset.Iic t) := by
    have hcomp_supp : (compMulti F V f).support ⊆
        diagSetAddHigher (embedNatHigher S) (Finset.Iic t) :=
      supp_compMulti_subset hV hf
    intro s hs
    rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
    · exact hcomp_supp h1
    · exact hN h2
  have hD_bound : ∀ s ∈ D.support, ∀ j : Fin m, s j ≤ μ + t := fun s hs j ↦ by
    rcases mem_diagSetAddHigher.mp (hD_supp hs) with ⟨i, hi, r, hr, hshift⟩
    rw [embedNatHigher_boxSupport (by omega : μ < n), mem_boxFinset] at hi
    have hr_le : r ≤ t := Finset.mem_Iic.mp hr
    have hsj : s j = i j + r := by rw [← hshift, diagShiftHigher_apply]
    have hij := hi j
    omega
  have hD_lt : ∀ s ∈ D.support, ∀ j : Fin m, s j < n := fun s hs j ↦ by
    have hb := hD_bound s hs j
    omega
  obtain ⟨j₀, hj₀⟩ := hmin
  have hqDeg_le : qDegCoord j₀ D ≤ n - Θ - 1 := by
    rw [qDegCoord_def, Finset.sup_le_iff]
    intro s hs
    have hb := hD_bound s hs j₀
    omega
  have hD_eval : ∀ i : Fin m → Fin n,
      evalMultilinear F D (fun j ↦ α (i j)) = evalUniLinearMap F V (-E i) := fun i ↦ by
    have hcomp_ev : evalMultilinear F (compMulti F V f) (fun j ↦ α (i j)) =
        evalUniLinearMap F V (C i) := by
      rw [evalMultilinear_compMulti]
    have hev := heval i
    rw [Pi.add_apply] at hev
    calc evalMultilinear F D (fun j ↦ α (i j))
        = evalMultilinear F (compMulti F V f) (fun j ↦ α (i j)) -
            evalMultilinear F N (fun j ↦ α (i j)) := by
          dsimp only [D]
          exact evalMultilinear_sub _ _ _
      _ = evalUniLinearMap F V (C i) - evalUniLinearMap F V (C i + E i) := by
          rw [hcomp_ev, hev]
      _ = evalUniLinearMap F V (-E i) := by
          rw [map_add, map_neg, sub_add_eq_sub_sub, sub_self, zero_sub]
  let Vpi : ArrayM (m - 1) n L →ₗ[F] ArrayM (m - 1) n L :=
    { toFun := fun v p ↦ evalUniLinearMap F V (v p)
      map_add' := fun u v ↦ by ext p; exact map_add (evalUniLinearMap F V) (u p) (v p)
      map_smul' := fun c v ↦ by ext p; exact map_smul (evalUniLinearMap F V) c (v p) }
  let sliceEvalMap : L →ₗ[F] ArrayM (m - 1) n L :=
    { toFun := fun x p ↦ evalMultilinear F D (insertCoord j₀ x (fun a ↦ α (p a)))
      map_add' := fun x₁ x₂ ↦ by
        classical
        ext p
        rw [evalMultilinear_eq_evalMultilinearMap]
        have hupd : ∀ w : L,
            insertCoord j₀ w (fun a ↦ α (p a)) =
              Function.update (insertCoord j₀ 0 (fun a ↦ α (p a))) j₀ w := fun w ↦ by
          ext k
          by_cases hk : k = j₀
          · rw [hk, insertCoord_self, Function.update_self]
          · obtain ⟨a, rfl⟩ := exists_skipCoord_of_ne hk
            simp [Function.update_of_ne hk]
        rw [hupd (x₁ + x₂), (evalMultilinearMap F D).map_update_add, ← hupd x₁, ← hupd x₂]
        simp only [Pi.add_apply, evalMultilinear_eq_evalMultilinearMap]
      map_smul' := fun c x ↦ by
        classical
        ext p
        rw [evalMultilinear_eq_evalMultilinearMap]
        have hupd : ∀ w : L,
            insertCoord j₀ w (fun a ↦ α (p a)) =
              Function.update (insertCoord j₀ 0 (fun a ↦ α (p a))) j₀ w := fun w ↦ by
          ext k
          by_cases hk : k = j₀
          · rw [hk, insertCoord_self, Function.update_self]
          · obtain ⟨a, rfl⟩ := exists_skipCoord_of_ne hk
            simp [Function.update_of_ne hk]
        rw [hupd (c • x), (evalMultilinearMap F D).map_update_smul, ← hupd x]
        simp only [Pi.smul_apply, Algebra.smul_def, RingHom.id_apply,
          evalMultilinear_eq_evalMultilinearMap] }
  have hker : LinearMap.ker sliceEvalMap = higherRadical j₀ (evalMultilinearMap F D) := by
    ext x
    rw [LinearMap.mem_ker, mem_higherRadical_iff_insertCoord]
    constructor
    · intro hx
      exact multilinear_insertCoord_eq_zero_of_basis α (evalMultilinearMap F D) j₀
        (fun p ↦ by
          have hp := congr_fun hx p
          simpa [sliceEvalMap, evalMultilinear_eq_evalMultilinearMap] using hp)
    · intro hx
      ext p
      change evalMultilinear F D (insertCoord j₀ x (fun a ↦ α (p a))) = 0
      rw [evalMultilinear_eq_evalMultilinearMap]
      exact hx (fun a ↦ α (p a))
  have hrange : LinearMap.range sliceEvalMap ≤ (higherSliceSpace j₀ F E).map Vpi := by
    rintro v ⟨x, rfl⟩
    rw [← α.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i₀ _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.mem_map.mpr ⟨-(higherSlice j₀ E i₀), Submodule.neg_mem _ ?_, ?_⟩
    · rw [higherSliceSpace_def]
      exact Submodule.subset_span ⟨i₀, rfl⟩
    · ext p
      change evalUniLinearMap F V (-(higherSlice j₀ E i₀ p)) =
        evalMultilinear F D (insertCoord j₀ (α i₀) (fun a ↦ α (p a)))
      have harg : (fun k : Fin m ↦ α (insertCoord j₀ i₀ p k)) =
          insertCoord j₀ (α i₀) (fun a ↦ α (p a)) := by
        ext k
        by_cases hk : k = j₀
        · rw [hk, insertCoord_self, insertCoord_self]
        · obtain ⟨a, rfl⟩ := exists_skipCoord_of_ne hk
          simp
      rw [higherSlice_apply, ← hD_eval (insertCoord j₀ i₀ p), harg]
  have hdim_range : Module.finrank F (LinearMap.range sliceEvalMap) ≤ Θ := by
    have _ : Module.Finite F (Submodule.span F (Set.range (higherSlice j₀ E))) :=
      Module.Finite.span_of_finite F (Set.finite_range _)
    have _ : Module.Finite F (higherSliceSpace j₀ F E) :=
      Module.Finite.equiv (LinearEquiv.ofEq _ _ (higherSliceSpace_def j₀ F E)).symm
    calc Module.finrank F (LinearMap.range sliceEvalMap)
        ≤ Module.finrank F ((higherSliceSpace j₀ F E).map Vpi) := Submodule.finrank_mono hrange
      _ ≤ Module.finrank F (higherSliceSpace j₀ F E) := Submodule.finrank_map_le _ _
      _ = higherSliceWeight j₀ F E := (higherSliceWeight_def j₀ F E).symm
      _ ≤ Θ := hj₀
  have hrn := LinearMap.finrank_range_add_finrank_ker sliceEvalMap
  rw [hfinL, hker] at hrn
  have hrad := finrank_higherRadical_le_qDegCoord α j₀ hD_ne hD_lt
  omega

end HigherRadicalCriterion

section HigherSumSliceWeight

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

variable (F) in
/-- Minimum slice-space weight $\min_{j \in \mathrm{Fin}\,m} w_{\mathrm{ss}_j}(T)$. -/
noncomputable def higherMinSliceWeight {m n : ℕ} (T : ArrayM m n L) : ℕ :=
  sInf {w : ℕ | ∃ j : Fin m, higherSliceWeight j F T = w}

theorem higherMinSliceWeight_def {m n : ℕ} (T : ArrayM m n L) :
    higherMinSliceWeight F T = sInf {w : ℕ | ∃ j : Fin m, higherSliceWeight j F T = w} := by rfl

lemma higherMinSliceWeight_le {m n : ℕ} (T : ArrayM m n L) (j : Fin m) :
    higherMinSliceWeight F T ≤ higherSliceWeight j F T :=
  Nat.sInf_le ⟨j, rfl⟩

lemma exists_eq_higherMinSliceWeight {m n : ℕ} [NeZero m] (T : ArrayM m n L) :
    ∃ j : Fin m, higherSliceWeight j F T = higherMinSliceWeight F T := by
  have hne : {w : ℕ | ∃ j : Fin m, higherSliceWeight j F T = w}.Nonempty :=
    ⟨higherSliceWeight 0 F T, 0, rfl⟩
  exact Nat.sInf_mem hne

lemma le_higherMinSliceWeight_iff {m n : ℕ} [NeZero m] (T : ArrayM m n L) (k : ℕ) :
    k ≤ higherMinSliceWeight F T ↔ ∀ j : Fin m, k ≤ higherSliceWeight j F T := by
  constructor
  · intro h j
    exact le_trans h (higherMinSliceWeight_le T j)
  · intro h
    obtain ⟨j, hj⟩ := exists_eq_higherMinSliceWeight (F := F) T
    exact hj ▸ h j

@[simp, grind =] lemma higherMinSliceWeight_zero {m n : ℕ} [NeZero m] :
    higherMinSliceWeight F (0 : ArrayM m n L) = 0 := by
  exact Nat.eq_zero_of_le_zero ((higherMinSliceWeight_le _ 0).trans (by simp))

lemma higherMinSliceWeight_eq_zero_iff {m n : ℕ} [NeZero m] [FiniteDimensional F L]
    (T : ArrayM m n L) : higherMinSliceWeight F T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ higherMinSliceWeight_zero⟩
  obtain ⟨j, hj⟩ := exists_eq_higherMinSliceWeight (F := F) T
  exact (higherSliceWeight_eq_zero_iff j T).mp (hj.trans h)

variable (F) in
/-- Higher-order combined slice-and-fibre weight
$w_{\Sigma\mathrm{ss}}(T) := w_{\mathrm{fs}_{m+1}}(T) +
\min_{j \in \mathrm{Fin}\,m} w_{\mathrm{ss}_j}(T)$ (Equation (23)). -/
noncomputable def higherSumSliceWeight {m n : ℕ} (T : ArrayM m n L) : ℕ :=
  higherFibreWeight F T + higherMinSliceWeight F T

theorem higherSumSliceWeight_def {m n : ℕ} (T : ArrayM m n L) :
    higherSumSliceWeight F T = higherFibreWeight F T + higherMinSliceWeight F T := by rfl

@[simp, grind =] lemma higherSumSliceWeight_zero {m n : ℕ} [NeZero m] :
    higherSumSliceWeight F (0 : ArrayM m n L) = 0 := by
  simp [higherSumSliceWeight_def]

lemma higherFibreWeight_le_sub_two_of_higherSumSliceWeight_le {m n μ : ℕ} [NeZero m]
    [FiniteDimensional F L] (hμ : μ + 1 < n)
    {E : ArrayM m n L} (hsum : higherSumSliceWeight F E ≤ n - μ - 1) :
    higherFibreWeight F E ≤ n - μ - 2 := by
  by_cases hE : E = 0
  · subst hE
    rw [higherFibreWeight_zero]
    exact Nat.zero_le _
  · have hmin_ne : higherMinSliceWeight F E ≠ 0 :=
      mt (higherMinSliceWeight_eq_zero_iff E).mp hE
    rw [higherSumSliceWeight_def] at hsum
    omega

end HigherSumSliceWeight

section HigherRadicalCorollary6_5

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Helper form of **Corollary 6.6 (Equation (23), line 1646)**: at
$t = w_{\mathrm{fs}_{m+1}}(E)$, if $w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$, then every
solution $(V, N)$ of Problem 6.4 satisfies $V \circ f = N$. -/
theorem decodingConditionHigherRadical_at_fibreWeight {m n μ : ℕ} [NeZero m] (hμ : μ + 1 < n)
    (α : Module.Basis (Fin n) F L) {f : MultilinearizedPoly m L}
    (hf : f.support ⊆ embedNatHigher (boxSupport (n := n) (fun _ : Fin m ↦ μ)))
    {E : ArrayM m n L} (hsum : higherSumSliceWeight F E ≤ n - μ - 1)
    {V : LinearizedPoly L} {N : MultilinearizedPoly m L}
    (hsol : IsHigherRadicalProbSol F α (boxSupport (n := n) (fun _ : Fin m ↦ μ))
      (higherFibreWeight F E)
      ((fun i : Fin m → Fin n ↦ evalMultilinear F f (fun j ↦ α (i j))) + E) V N) :
    compMulti F V f = N := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_higherMinSliceWeight (F := F) E
  rw [higherSumSliceWeight_def] at hsum
  have hΘ : n - μ - 1 - higherFibreWeight F E ≤ n - μ - 1 := Nat.sub_le _ _
  have hj₀_le : higherSliceWeight j₀ F E ≤ n - μ - 1 - higherFibreWeight F E := by omega
  have ht : n - μ - 1 - (n - μ - 1 - higherFibreWeight F E) = higherFibreWeight F E := by omega
  rw [← ht] at hsol
  exact higherRadicalCriterion hμ hΘ α hf ⟨j₀, hj₀_le⟩ hsol

/-- **Corollary 6.6 (Equation (23), lines 1643–1648)**: If $m \ge 1$, $\mu + 1 < n$, and
$w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$, then there exists $t \in \llbracket 0, n - 1
\rrbracket$ such that every solution $(V, N)$ of Problem 6.4 with parameters $(\mathcal{S}, t,
C + E)$ satisfies $V \circ f = N$. -/
theorem decodingConditionHigherRadical {m n μ : ℕ} [NeZero m] (hμ : μ + 1 < n)
    (α : Module.Basis (Fin n) F L) {f : MultilinearizedPoly m L}
    (hf : f.support ⊆ embedNatHigher (boxSupport (n := n) (fun _ : Fin m ↦ μ)))
    {E : ArrayM m n L} (hsum : higherSumSliceWeight F E ≤ n - μ - 1) :
    ∃ t : ℕ, t < n ∧ ∀ V N,
      IsHigherRadicalProbSol F α (boxSupport (n := n) (fun _ : Fin m ↦ μ)) t
        ((fun i : Fin m → Fin n ↦ evalMultilinear F f (fun j ↦ α (i j))) + E) V N →
      compMulti F V f = N := by
  have hlt : higherFibreWeight F E < n := by
    rw [higherSumSliceWeight_def] at hsum
    omega
  exact ⟨higherFibreWeight F E, hlt, fun _ _ hsol ↦
    decodingConditionHigherRadical_at_fibreWeight hμ α hf hsum hsol⟩

end HigherRadicalCorollary6_5

/-! ### Higher-Order Radical Decoders and Algorithm 7 -/

section HigherRadicalAlgorithms

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

variable (F) in
/-- Fixed-weight higher-order radical decoder (higher-order analog of Algorithm 3), solving
Problem 6.4 at weight bound $t$ on $\mathcal{S} = \llbracket 0, \mu \rrbracket^m$ and factoring
$N = V \circ f$ via `algHigherLeftFactor`. -/
noncomputable def algHigherRadicalDecWithWeight {m n : ℕ} [NeZero m]
    (α : Module.Basis (Fin n) F L) (μ t : ℕ) (R : ArrayM m n L) : Option (ArrayM m n L) :=
  have : FiniteDimensional F L := Module.Finite.of_basis α
  let S := boxSupport (n := n) (fun _ : Fin m ↦ μ)
  let _ := Classical.propDecidable
  if h : ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly m L,
      V ≠ 0 ∧ IsHigherRadicalProbSol F α S t R V N then
    let V := h.choose
    let N := h.choose_spec.choose
    let f := algHigherLeftFactor F (embedNatHigher S) V N
    some (fun i : Fin m → Fin n ↦ evalMultilinear F f (fun j ↦ α (i j)))
  else none

theorem algHigherRadicalDecWithWeight_eq_some {m n μ t : ℕ} [NeZero m]
    (hμ : μ + 1 < n) (ht : t ≤ n - μ - 1) (α : Module.Basis (Fin n) F L)
    {f : MultilinearizedPoly m L}
    (hf : f.support ⊆ embedNatHigher (boxSupport (n := n) (fun _ : Fin m ↦ μ)))
    {E : ArrayM m n L} (hwt : higherFibreWeight F E ≤ t)
    (hmin : higherMinSliceWeight F E ≤ n - μ - 1 - t) :
    let C : ArrayM m n L := fun i ↦ evalMultilinear F f (fun j ↦ α (i j))
    algHigherRadicalDecWithWeight F α μ t (C + E) = some C := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  intro C
  set S : Finset (Fin m → Fin n) := boxSupport (n := n) (fun _ : Fin m ↦ μ)
  have hex : ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly m L,
      V ≠ 0 ∧ IsHigherRadicalProbSol F α S t (C + E) V N :=
    exists_nonzero_higherRadical_sol_of_fibreWeight_le α hf hwt
  rw [algHigherRadicalDecWithWeight]
  split_ifs with h
  · let V := h.choose
    let N := h.choose_spec.choose
    have hV_ne : V ≠ 0 := h.choose_spec.choose_spec.1
    have hsol : IsHigherRadicalProbSol F α S t (C + E) V N := h.choose_spec.choose_spec.2
    have hΘ : n - μ - 1 - t ≤ n - μ - 1 := Nat.sub_le _ _
    have hrad_t : n - μ - 1 - (n - μ - 1 - t) = t := by omega
    rw [← hrad_t] at hsol
    obtain ⟨j₀, hj₀⟩ := exists_eq_higherMinSliceWeight (F := F) E
    have hmin' : higherSliceWeight j₀ F E ≤ n - μ - 1 - t := hj₀ ▸ hmin
    have hcomp : compMulti F V f = N := higherRadicalCriterion hμ hΘ α hf ⟨j₀, hmin'⟩ hsol
    change some (fun i : Fin m → Fin n ↦
      evalMultilinear F (algHigherLeftFactor F (embedNatHigher S) V N) (fun j ↦ α (i j))) =
      some C
    rw [← hcomp, algHigherLeftFactor_compMulti (embedNatHigher S) hV_ne hf]
  · exact False.elim (h hex)

/-- When $\mu + t < n$, any non-zero solution $(V, N)$ of Problem 6.4 satisfies $V \ne 0$. -/
theorem sol_ne_zero_iff_fst_ne_zero_higher {m n μ t : ℕ} (hμt : μ + t < n)
    (α : Module.Basis (Fin n) F L) (R : ArrayM m n L)
    {V : LinearizedPoly L} {N : MultilinearizedPoly m L}
    (hsol : IsHigherRadicalProbSol F α (boxSupport (n := n) (fun _ : Fin m ↦ μ)) t R V N) :
    (V ≠ 0 ∨ N ≠ 0) ↔ V ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro (hV | hN)
    · exact hV
    · intro hV0
      apply hN
      rcases hsol with ⟨_, hN_supp, heval⟩
      have hN_lt : ∀ s ∈ N.support, ∀ j : Fin m, s j < n := fun s hs j ↦ by
        rcases mem_diagSetAddHigher.mp (hN_supp hs) with ⟨i, hi, r, hr, hshift⟩
        rw [embedNatHigher_boxSupport (by omega : μ < n), mem_boxFinset] at hi
        have hr_le : r ≤ t := Finset.mem_Iic.mp hr
        have hsj : s j = i j + r := by rw [← hshift, diagShiftHigher_apply]
        have hij := hi j
        omega
      refine eq_zero_of_evalMultilinear_eq_zero α hN_lt fun i ↦ ?_
      rw [← heval i, hV0, evalUniLinearMap_zero, LinearMap.zero_apply]
  · exact Or.inl

/-- Higher-order minimal-support equivalence (analog of Corollary 4.11): under
$w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$, $\mu + 1 < n$, and $t \le n - \mu - 2$, Problem 6.4
for $(\mathcal{S}, t, C + E)$ has a non-zero solution iff $w_{\mathrm{fs}_{m+1}}(E) \le t$. -/
theorem exists_nonzero_higherRadicalProbSol_iff {m n μ t : ℕ} [NeZero m]
    (hμ : μ + 1 < n) (ht : t ≤ n - μ - 2) (α : Module.Basis (Fin n) F L)
    {f : MultilinearizedPoly m L}
    (hf : f.support ⊆ embedNatHigher (boxSupport (n := n) (fun _ : Fin m ↦ μ)))
    {E : ArrayM m n L} (hsum : higherSumSliceWeight F E ≤ n - μ - 1) :
    let C : ArrayM m n L := fun i ↦ evalMultilinear F f (fun j ↦ α (i j))
    (∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly m L,
      (V ≠ 0 ∨ N ≠ 0) ∧
        IsHigherRadicalProbSol F α (boxSupport (n := n) (fun _ : Fin m ↦ μ)) t (C + E) V N) ↔
      higherFibreWeight F E ≤ t := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  intro C
  constructor
  · rintro ⟨V, N, hnz, hsol⟩
    have hV_ne : V ≠ 0 := (sol_ne_zero_iff_fst_ne_zero_higher (by omega) α (C + E) hsol).mp hnz
    by_contra hnot
    have hlt : t < higherFibreWeight F E := lt_of_not_ge hnot
    rw [higherSumSliceWeight_def] at hsum
    have hΘ : n - μ - 1 - t ≤ n - μ - 1 := Nat.sub_le _ _
    obtain ⟨j₀, hj₀⟩ := exists_eq_higherMinSliceWeight (F := F) E
    have hj₀_le : higherSliceWeight j₀ F E ≤ n - μ - 1 - t := by omega
    have hrad_t : n - μ - 1 - (n - μ - 1 - t) = t := by omega
    have hsol' := hsol
    rw [← hrad_t] at hsol'
    have hcomp : compMulti F V f = N := higherRadicalCriterion hμ hΘ α hf ⟨j₀, hj₀_le⟩ hsol'
    have hV_van : ∀ i : Fin m → Fin n, evalUniLinearMap F V (E i) = 0 := fun i ↦ by
      have hev := hsol.2.2 i
      dsimp only [C] at hev
      rw [Pi.add_apply, map_add, ← hcomp, evalMultilinear_compMulti] at hev
      exact add_left_cancel (hev.trans (add_zero _).symm)
    have hsub : higherEntrySpan F E ≤ LinearMap.ker (evalUniLinearMap F V) := by
      rw [higherEntrySpan_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hV_van i
    have hfw : higherFibreWeight F E ≤ qDeg V := by
      rw [higherFibreWeight_def]
      exact le_trans (Submodule.finrank_mono hsub) (finrank_ker_evalUniLinearMap_le_qDeg V hV_ne)
    have hqdeg_le : qDeg V ≤ t := by
      rw [qDeg_def, Finset.sup_le_iff]
      intro ℓ hℓ
      exact Finset.mem_Iic.mp (hsol.1 hℓ)
    omega
  · intro hle
    obtain ⟨V, N, hV_ne, hsol⟩ := exists_nonzero_higherRadical_sol_of_fibreWeight_le α hf hle
    exact ⟨V, N, Or.inl hV_ne, hsol⟩

theorem compMulti_eq_of_minimal_deg {m n μ δ : ℕ} [NeZero m]
    (hμ : μ + 1 < n) (hδ : δ ≤ n - μ - 2) (α : Module.Basis (Fin n) F L)
    {f : MultilinearizedPoly m L}
    (hf : f.support ⊆ embedNatHigher (boxSupport (n := n) (fun _ : Fin m ↦ μ)))
    {E : ArrayM m n L} (hsum : higherSumSliceWeight F E ≤ n - μ - 1)
    {V : LinearizedPoly L} {N : MultilinearizedPoly m L} (hnz : V ≠ 0 ∨ N ≠ 0)
    (hsol : IsHigherRadicalProbSol F α (boxSupport (n := n) (fun _ : Fin m ↦ μ)) δ
      ((fun i : Fin m → Fin n ↦ evalMultilinear F f (fun j ↦ α (i j))) + E) V N)
    (hmin_δ : ∀ δ' < δ, ¬ ∃ V' N', (V' ≠ 0 ∨ N' ≠ 0) ∧
      IsHigherRadicalProbSol F α (boxSupport (n := n) (fun _ : Fin m ↦ μ)) δ'
        ((fun i : Fin m → Fin n ↦ evalMultilinear F f (fun j ↦ α (i j))) + E) V' N') :
    δ = higherFibreWeight F E ∧ compMulti F V f = N := by
  have hge : higherFibreWeight F E ≤ δ :=
    (exists_nonzero_higherRadicalProbSol_iff hμ hδ α hf hsum).mp ⟨V, N, hnz, hsol⟩
  have hle : δ ≤ higherFibreWeight F E := by
    by_contra hnot
    have hlt : higherFibreWeight F E < δ := lt_of_not_ge hnot
    obtain ⟨V', N', hV', hsol'⟩ :=
      exists_nonzero_higherRadical_sol_of_fibreWeight_le α hf (le_refl _)
    exact hmin_δ (higherFibreWeight F E) hlt ⟨V', N', Or.inl hV', hsol'⟩
  have hEq : δ = higherFibreWeight F E := le_antisymm hle hge
  refine ⟨hEq, ?_⟩
  subst hEq
  exact decodingConditionHigherRadical_at_fibreWeight hμ α hf hsum hsol

variable (F) in
/-- **Algorithm 7 (`\label{alg:generalradicaldecoder}`, lines 1649–1650)**:
Adaptive higher-order radical decoder on $\mathcal{S} = \llbracket 0, \mu \rrbracket^m$, finding the
smallest $\delta \le n - \mu - 2$ for which Problem 6.4 has a non-zero solution $(V, N)$,
computing $f$ via `algHigherLeftFactor`, and returning $\mathrm{ev}_\alpha(f)$ when
$V \ne 0$, $\mathrm{Supp}(f) \subseteq \mathcal{S}$, and $V \circ f = N$ (returning `none` when
factorisation fails). -/
noncomputable def algHigherRadicalDec {m n : ℕ} [NeZero m]
    (α : Module.Basis (Fin n) F L) (μ : ℕ) (R : ArrayM m n L) : Option (ArrayM m n L) :=
  have : FiniteDimensional F L := Module.Finite.of_basis α
  let S := boxSupport (n := n) (fun _ : Fin m ↦ μ)
  if μ + 1 < n then
    let _ := Classical.propDecidable
    if h : ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly m L,
        (V ≠ 0 ∨ N ≠ 0) ∧ IsHigherRadicalProbSol F α S (n - μ - 2) R V N then
      let P := fun δ : ℕ ↦ ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly m L,
        (V ≠ 0 ∨ N ≠ 0) ∧ IsHigherRadicalProbSol F α S δ R V N
      have hex : ∃ δ : ℕ, P δ := ⟨n - μ - 2, h⟩
      have hspec := Nat.find_spec hex
      let V := hspec.choose
      let N := hspec.choose_spec.choose
      let f := algHigherLeftFactor F (embedNatHigher S) V N
      if V ≠ 0 ∧ f.support ⊆ embedNatHigher S ∧ compMulti F V f = N then
        some (fun i : Fin m → Fin n ↦ evalMultilinear F f (fun j ↦ α (i j)))
      else none
    else none
  else none

theorem algHigherRadicalDec_def {m n : ℕ} [NeZero m]
    (α : Module.Basis (Fin n) F L) (μ : ℕ) (R : ArrayM m n L) :
    algHigherRadicalDec F α μ R =
      have : FiniteDimensional F L := Module.Finite.of_basis α
      let S := boxSupport (n := n) (fun _ : Fin m ↦ μ)
      if μ + 1 < n then
        let _ := Classical.propDecidable
        if h : ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly m L,
            (V ≠ 0 ∨ N ≠ 0) ∧ IsHigherRadicalProbSol F α S (n - μ - 2) R V N then
          let P := fun δ : ℕ ↦ ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly m L,
            (V ≠ 0 ∨ N ≠ 0) ∧ IsHigherRadicalProbSol F α S δ R V N
          have hex : ∃ δ : ℕ, P δ := ⟨n - μ - 2, h⟩
          have hspec := Nat.find_spec hex
          let V := hspec.choose
          let N := hspec.choose_spec.choose
          let f := algHigherLeftFactor F (embedNatHigher S) V N
          if V ≠ 0 ∧ f.support ⊆ embedNatHigher S ∧ compMulti F V f = N then
            some (fun i : Fin m → Fin n ↦ evalMultilinear F f (fun j ↦ α (i j)))
          else none
        else none
      else none := by rfl

/-- **Soundness of Algorithm 7 (`\label{alg:generalradicaldecoder}`, line 1649)**:
Whenever $m \ge 1$, $\mu + 1 < n$, and $w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$,
`algHigherRadicalDec` recovers $C = \mathrm{ev}_\alpha(f)$ from $C + E$. -/
theorem algHigherRadicalDec_eq_some {m n μ : ℕ} [NeZero m] (hμ : μ + 1 < n)
    (α : Module.Basis (Fin n) F L) {f : MultilinearizedPoly m L}
    (hf : f.support ⊆ embedNatHigher (boxSupport (n := n) (fun _ : Fin m ↦ μ)))
    {E : ArrayM m n L} (hsum : higherSumSliceWeight F E ≤ n - μ - 1) :
    let C : ArrayM m n L := fun i ↦ evalMultilinear F f (fun j ↦ α (i j))
    algHigherRadicalDec F α μ (C + E) = some C := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  intro C
  set S : Finset (Fin m → Fin n) := boxSupport (n := n) (fun _ : Fin m ↦ μ)
  have hfw_le : higherFibreWeight F E ≤ n - μ - 2 :=
    higherFibreWeight_le_sub_two_of_higherSumSliceWeight_le hμ hsum
  have hex : ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly m L,
      (V ≠ 0 ∨ N ≠ 0) ∧ IsHigherRadicalProbSol F α S (n - μ - 2) (C + E) V N := by
    obtain ⟨V, N, hV, hsol⟩ := exists_nonzero_higherRadical_sol_of_fibreWeight_le α hf hfw_le
    exact ⟨V, N, Or.inl hV, hsol⟩
  rw [algHigherRadicalDec_def]
  dsimp only
  rw [ite_eq_left hμ, dite_eq_left hex]
  let P := fun δ : ℕ ↦ ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly m L,
    (V ≠ 0 ∨ N ≠ 0) ∧ IsHigherRadicalProbSol F α S δ (C + E) V N
  have hexP : ∃ δ : ℕ, P δ := ⟨n - μ - 2, hex⟩
  set δ := Nat.find hexP
  have hδ_le : δ ≤ n - μ - 2 := Nat.find_le hex
  have hspec := Nat.find_spec hexP
  let V := hspec.choose
  let N := hspec.choose_spec.choose
  have hnz : V ≠ 0 ∨ N ≠ 0 := hspec.choose_spec.choose_spec.1
  have hsol : IsHigherRadicalProbSol F α S δ (C + E) V N := hspec.choose_spec.choose_spec.2
  have hmin : ∀ δ' < δ, ¬ P δ' := fun δ' hlt ↦ Nat.find_min hexP hlt
  have ⟨hEq, hcomp⟩ := compMulti_eq_of_minimal_deg hμ hδ_le α hf hsum hnz hsol hmin
  have hV_ne : V ≠ 0 :=
    (sol_ne_zero_iff_fst_ne_zero_higher (by omega) α (C + E) hsol).mp hnz
  have hf_eq : algHigherLeftFactor F (embedNatHigher S) V N = f := by
    rw [← hcomp, algHigherLeftFactor_compMulti (embedNatHigher S) hV_ne hf]
  have hcond : V ≠ 0 ∧ (algHigherLeftFactor F (embedNatHigher S) V N).support ⊆ embedNatHigher S ∧
      compMulti F V (algHigherLeftFactor F (embedNatHigher S) V N) = N :=
    ⟨hV_ne, hf_eq ▸ hf, by rw [hf_eq, hcomp]⟩
  split_ifs with hif
  · exact congrArg some (by rw [hf_eq])
  · exact False.elim (hif hcond)

end HigherRadicalAlgorithms

section HigherRadicalWitness

private lemma reduceMultiMod_eq_of_support_lt {L : Type*} [Field L] {m n : ℕ} [NeZero n]
    {M : MultilinearizedPoly m L} (hM : ∀ s ∈ M.support, ∀ j : Fin m, s j < n)
    (p : Fin m → Fin n) :
    reduceMultiMod L m n M p = M (fun j ↦ (p j).1) := by
  have hMsum : ∑ s ∈ M.support, Finsupp.single s (M s) = M := by
    simpa [Finsupp.sum] using Finsupp.sum_single M
  conv_lhs => rw [← hMsum, map_sum, Finset.sum_apply]
  have hterm : ∀ s ∈ M.support,
      reduceMultiMod L m n (Finsupp.single s (M s)) p =
        if s = (fun j ↦ (p j).1) then M s else 0 := fun s hs ↦ by
    rw [reduceMultiMod_single]
    have hiff : ((fun j : Fin m ↦ (⟨s j % n, Nat.mod_lt (s j) (NeZero.pos n)⟩ : Fin n)) = p) ↔
        s = (fun j ↦ (p j).1) := by
      constructor
      · intro heq
        ext j
        have hj := congrArg Fin.val (congr_fun heq j)
        dsimp only at hj
        rwa [Nat.mod_eq_of_lt (hM s hs j)] at hj
      · intro heq
        subst heq
        ext j
        dsimp only
        exact Nat.mod_eq_of_lt (p j).isLt
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [Finset.sum_congr rfl hterm]
  by_cases hp : (fun j : Fin m ↦ (p j).1) ∈ M.support
  · rw [Finset.sum_eq_single (fun j ↦ (p j).1)]
    · simp only [↓reduceIte]
    · intro s _ hs_ne
      exact ite_eq_right (fun h ↦ hs_ne h)
    · intro hnot
      exact False.elim (hnot hp)
  · rw [Finsupp.notMem_support_iff.mp hp]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    exact ite_eq_right (fun h ↦ by subst h; exact absurd hs hp)

/-- **Negative witness for Algorithm 7 (Subsection 6.2, line 1650)**:
For $F = \mathbb{F}_2$, $n = 3$, $m = 2$, $\mu = 0$ ($\mathcal{S} = \{(0, 0)\}$, $n - \mu - 2 = 1$),
and $R = \mathrm{ev}_\alpha(X^2 Y^2)$ (represented by `Finsupp.single ![1, 1] (1 : L)`),
Problem 6.4 admits a non-zero solution at $\delta = 1 \le 1$ (e.g., $V(Z) = Z$, $N = X^2 Y^2$),
yet no $f$ supported on $\{(0, 0)\}$ satisfies $V \circ f = N$, so `algHigherRadicalDec` returns
`none`. -/
theorem algHigherRadicalDec_eq_none_witness {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (α : Module.Basis (Fin 3) (ZMod 2) L) :
    let R : ArrayM 2 3 L := fun i : Fin 2 → Fin 3 ↦
      evalMultilinear (ZMod 2) (Finsupp.single ![1, 1] (1 : L)) (fun j ↦ α (i j))
    algHigherRadicalDec (ZMod 2) α 0 R = none := by
  classical
  have : FiniteDimensional (ZMod 2) L := Module.Finite.of_basis α
  intro R
  set S : Finset (Fin 2 → Fin 3) := boxSupport (n := 3) (fun _ : Fin 2 ↦ 0)
  rw [algHigherRadicalDec_def]
  dsimp only
  have hlt : 0 + 1 < 3 := by omega
  rw [ite_eq_left hlt]
  by_cases hex : ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly 2 L,
      (V ≠ 0 ∨ N ≠ 0) ∧ IsHigherRadicalProbSol (ZMod 2) α S (3 - 0 - 2) R V N
  · rw [dite_eq_left hex]
    let P := fun δ : ℕ ↦ ∃ V : LinearizedPoly L, ∃ N : MultilinearizedPoly 2 L,
      (V ≠ 0 ∨ N ≠ 0) ∧ IsHigherRadicalProbSol (ZMod 2) α S δ R V N
    have hexP : ∃ δ : ℕ, P δ := ⟨3 - 0 - 2, hex⟩
    set δ := Nat.find hexP
    have hδ_le : δ ≤ 1 := by
      have h : δ ≤ 3 - 0 - 2 := Nat.find_le hex
      omega
    have hspec := Nat.find_spec hexP
    let V := hspec.choose
    let N := hspec.choose_spec.choose
    have hsol : IsHigherRadicalProbSol (ZMod 2) α S δ R V N := hspec.choose_spec.choose_spec.2
    let f := algHigherLeftFactor (ZMod 2) (embedNatHigher S) V N
    split_ifs with hif
    swap
    · rfl
    exfalso
    rcases hif with ⟨hV_ne, hf_supp, hcomp⟩
    change V ≠ 0 at hV_ne
    change f.support ⊆ embedNatHigher S at hf_supp
    change compMulti (ZMod 2) V f = N at hcomp
    have hS_eq : embedNatHigher S = boxFinset 2 0 := embedNatHigher_boxSupport (by omega : 0 < 3)
    have hV_supp : V.support ⊆ Finset.Iic 1 := fun ℓ hℓ ↦
      Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp (hsol.1 hℓ)) hδ_le)
    have hN_supp : N.support ⊆ diagSetAddHigher (boxFinset 2 0) (Finset.Iic 1) := by
      intro s hs
      rcases mem_diagSetAddHigher.mp (hsol.2.1 hs) with ⟨i, hi, r, hr, hshift⟩
      rw [hS_eq] at hi
      exact mem_diagSetAddHigher.mpr
        ⟨i, hi, r, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hr) hδ_le), hshift⟩
    have hN_le1 : ∀ s ∈ N.support, ∀ j : Fin 2, s j ≤ 1 := fun s hs j ↦ by
      rcases mem_diagSetAddHigher.mp (hN_supp hs) with ⟨i, hi, r, hr, hshift⟩
      rw [mem_boxFinset] at hi
      have hi0 : i j ≤ 0 := hi j
      have hr1 : r ≤ 1 := Finset.mem_Iic.mp hr
      have hsj : s j = i j + r := by rw [← hshift, diagShiftHigher_apply]
      omega
    have hN_lt3 : ∀ s ∈ N.support, ∀ j : Fin 2, s j < 3 := fun s hs j ↦ by
      have := hN_le1 s hs j
      omega
    have hN_22 : N ![2, 2] = 0 := by
      by_contra hne
      have hle := hN_le1 ![2, 2] (Finsupp.mem_support_iff.mpr hne) 0
      change 2 ≤ 1 at hle
      omega
    have hV_eq : V = Finsupp.single 0 (V 0) + Finsupp.single 1 (V 1) := by
      ext ℓ
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      rcases Nat.lt_trichotomy ℓ 1 with h0 | rfl | hgt
      · have hℓ0 : ℓ = 0 := by omega
        subst hℓ0
        simp
      · simp
      · have hnot : ℓ ∉ V.support := fun hmem ↦ by
          have hle := Finset.mem_Iic.mp (hV_supp hmem)
          omega
        have h0 : ¬ (0 : ℕ) = ℓ := by omega
        have h1 : ¬ (1 : ℕ) = ℓ := by omega
        rw [Finsupp.notMem_support_iff.mp hnot, ite_eq_right (fun h ↦ absurd h h0),
          ite_eq_right (fun h ↦ absurd h h1), add_zero]
    let P₀ : MultilinearizedPoly 2 L := Finsupp.single ![1, 1] (1 : L)
    have hP₀ : quotEvalEquivHigher α (Submodule.Quotient.mk P₀) = R := by
      ext i
      rw [quotEvalEquivHigher_mk_apply]
    have hquot : compMulti (ZMod 2) V P₀ - N ∈ subspaceUXBullet L 2 3 :=
      ((isHigherRadicalProbSol_iff_quot α S δ hP₀ V N).mp hsol).2.2
    rw [subspaceUXBullet_def, LinearMap.mem_ker, map_sub, sub_eq_zero] at hquot
    have hcompP₀ : compMulti (ZMod 2) V P₀ =
        Finsupp.single ![1, 1] (V 0) + Finsupp.single ![2, 2] (V 1) := by
      conv_lhs => rw [hV_eq]
      rw [compMulti_add_left, compMulti_single_left, compMulti_single_left]
      dsimp only [P₀]
      rw [frobPowMulti_single, frobPowMulti_single, one_pow, one_pow,
        Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        diagShiftHigher_zero]
      have hshift1 : diagShiftHigher (![1, 1] : Fin 2 → ℕ) 1 = ![2, 2] := by
        ext j
        fin_cases j <;> simp
      rw [hshift1]
    have hmod1 : (fun j : Fin 2 ↦ (⟨(![1, 1] : Fin 2 → ℕ) j % 3,
        Nat.mod_lt _ (NeZero.pos 3)⟩ : Fin 3)) = ![1, 1] := by
      ext j
      fin_cases j <;> simp
    have hmod2 : (fun j : Fin 2 ↦ (⟨(![2, 2] : Fin 2 → ℕ) j % 3,
        Nat.mod_lt _ (NeZero.pos 3)⟩ : Fin 3)) = ![2, 2] := by
      ext j
      fin_cases j <;> simp
    have hLHS : ∀ p : Fin 2 → Fin 3,
        reduceMultiMod L 2 3 (compMulti (ZMod 2) V P₀) p =
          (if (![1, 1] : Fin 2 → Fin 3) = p then V 0 else 0) +
            (if (![2, 2] : Fin 2 → Fin 3) = p then V 1 else 0) := fun p ↦ by
      rw [hcompP₀, map_add, Pi.add_apply, reduceMultiMod_single, reduceMultiMod_single]
      simp only [hmod1, hmod2]
    have hne12 : (![1, 1] : Fin 2 → Fin 3) ≠ ![2, 2] :=
      fun h ↦ absurd (congr_fun h 0) (by decide)
    have h22 := congr_fun hquot (![2, 2] : Fin 2 → Fin 3)
    rw [hLHS, reduceMultiMod_eq_of_support_lt hN_lt3] at h22
    have hval22 : (fun j : Fin 2 ↦ ((![2, 2] : Fin 2 → Fin 3) j).1) = ![2, 2] := by
      ext j
      fin_cases j <;> simp
    simp only [hval22, hN_22, hne12, ↓reduceIte, zero_add] at h22
    have h11 := congr_fun hquot (![1, 1] : Fin 2 → Fin 3)
    rw [hLHS, reduceMultiMod_eq_of_support_lt hN_lt3] at h11
    have hval11 : (fun j : Fin 2 ↦ ((![1, 1] : Fin 2 → Fin 3) j).1) = ![1, 1] := by
      ext j
      fin_cases j <;> simp
    simp only [hval11, ↓reduceIte, hne12.symm, add_zero] at h11
    have hV0_ne : V 0 ≠ 0 := by
      intro hV0
      apply hV_ne
      rw [hV_eq, hV0, h22, Finsupp.single_zero, Finsupp.single_zero, add_zero]
    have hV_supp0 : V.support ⊆ ({0} : Finset ℕ) := by
      intro ℓ hℓ
      have hle := Finset.mem_Iic.mp (hV_supp hℓ)
      rw [Finset.mem_singleton]
      by_contra hne0
      have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      exact Finsupp.mem_support_iff.mp hℓ h22
    have hf_supp0 : f.support ⊆ boxFinset 2 0 := hS_eq ▸ hf_supp
    have hcomp_supp := supp_compMulti_subset (F := ZMod 2) hV_supp0 hf_supp0
    have h11_not : (![1, 1] : Fin 2 → ℕ) ∉ (compMulti (ZMod 2) V f).support := by
      intro hmem
      rcases mem_diagSetAddHigher.mp (hcomp_supp hmem) with ⟨i, hi, r, hr, hshift⟩
      rw [mem_boxFinset] at hi
      rw [Finset.mem_singleton] at hr
      subst hr
      have hi0 : i 0 ≤ 0 := hi 0
      have hs0 := congr_fun hshift 0
      rw [diagShiftHigher_apply] at hs0
      change i 0 + 0 = 1 at hs0
      omega
    have hN11_zero : N ![1, 1] = 0 := by
      rw [← hcomp]
      exact Finsupp.notMem_support_iff.mp h11_not
    exact hV0_ne (h11.trans hN11_zero)
  · rw [dite_eq_right hex]

end HigherRadicalWitness

end Papers.arxiv_2604_16105
