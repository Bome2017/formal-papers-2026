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

public import Papers.arxiv_2601_12165.IMPSRepresentation
public import Papers.arxiv_2601_12165.TransitionPolynomials

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Fin.Rev
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Root-State Wavefunction Expansions and Coefficient Factorization

Formalization of Section 1.1 (`def:Wwithb`, `thm:root states`, fermion no-double-occupancy
restriction) and Section 3.3 (`thm:factorizationw`) from Severin Schraven and Simone Warzel,
*"Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications"*
(`arXiv:2601.12165v3`).

## Main declarations

- `wProdWith`, `evalTransitionAnnihil`, `wCoeff`, `wCoeff_eq_transitionPoly`: shifted vertex
  products, boundary annihilation evaluation, and root-state MPS coefficients.
- `monomialSymm_mul_vandermonde_eq_mps_partitions`,
  `monomialSymm_mul_vandermonde_eq_transitionAnnihil`, `wCoeff_rootPart`,
  `monomialSymm_mul_vandermonde_eq_mps_fermion`: main root-state expansion theorem and fermion
  restriction.
- `wProdWith_partConcat_inner_eq_zero`, `wProdWith_partConcat_inner_mul`, `wCoeff_partConcat`:
  vanishing and factorization theorem for concatenated root partitions.

## Formalization Notes

- Uniqueness of `transitionPoly b` holds for alphabets of size `M ≥ b.weight` (and stably in
  `TauCeti.SymmetricFunction`), whereas for `N < b.weight` it fails (witnessed by `N = 1`,
  `b = (2)` in `thm_root_states_transitionPoly_nonunique_of_lt`).
- Boundary annihilation operator evaluation requires `1 ≤ q` to avoid totalized division by `0` in
  `1 / Real.sqrt q`.
-/

public section

namespace Papers.arxiv_2601_12165

open scoped ComplexConjugate InnerProductSpace Papers.arxiv_2601_12165
open MvPolynomial

noncomputable section

section WWithBAndBoundaryAnnihil

private lemma int_mul_sub_one_div_two (N : ℕ) :
    (N : ℤ) * ((N : ℤ) - 1) / 2 = ((N * (N - 1) / 2 : ℕ) : ℤ) := by
  rcases N with _ | n; · simp
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring]; exact_mod_cast rfl

private lemma sum_mul_val_fin (q N : ℕ) :
    ∑ j : Fin N, (q : ℤ) * j.1 = (q : ℤ) * (N * (N - 1) / 2) := by
  have h : ∑ j : Fin N, (j.1 : ℤ) = ((N * (N - 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) N).trans (Finset.sum_range_id N)
  rw [← Finset.mul_sum, h, ← int_mul_sub_one_div_two N]

/-- Shifted vertex-operator product `W(λ, b) = W(λ - b)` on `VirtualFockCore`. -/
def wProdWith (q N : ℕ) (lam b : Fin N → ℤ) : Module.End ℂ VirtualFockCore :=
  wProd q fun j ↦ lam j - b j
/-- Unfolding lemma for `wProdWith`. -/
theorem wProdWith_def (q N : ℕ) (lam b : Fin N → ℤ) :
    wProdWith q N lam b = wProd q fun j ↦ lam j - b j := by rfl
/-- When `b = 0`, `wProdWith q N lam 0` reduces to `wProd q lam`. -/
@[simp] theorem wProdWith_zero_right (q N : ℕ) (lam : Fin N → ℤ) :
    wProdWith q N lam 0 = wProd q lam := by rw [wProdWith_def]; simp
/-- Empty `wProdWith` equals the identity operator. -/
@[simp] theorem wProdWith_zero_len (q : ℕ) (lam b : Fin 0 → ℤ) :
    wProdWith q 0 lam b = 1 := by rw [wProdWith_def, wProd_zero]
/-- Explicit `wListProd` form of `W(λ, b)`. -/
theorem wProdWith_eq_wListProd (q N : ℕ) (lam b : Fin N → ℤ) :
    wProdWith q N lam b = wListProd q fun i ↦ lam i.rev - (q : ℤ) * i.rev - b i.rev := by
  rw [wProdWith_def, wProd_def]; congr 1; funext i; ring
/-- Permutation equivariance of `W(λ, b)` when permuting `λ` and `b` together. -/
theorem wProdWith_perm (q N : ℕ) (lam b : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) :
    wProdWith q N lam b =
      (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) • wProdWith q N (lam ∘ σ) (b ∘ σ) := by
  rw [wProdWith_def, wProdWith_def]; exact wProd_perm q _ σ

private def annihilSubalgebra : Subalgebra ℂ (Module.End ℂ VirtualFockCore) :=
  Algebra.adjoin ℂ (Set.range annihilMode)

private instance instIsMulCommutativeAnnihilSubalgebra :
    IsMulCommutative annihilSubalgebra :=
  Algebra.isMulCommutative_adjoin ℂ fun _ ⟨m, hm⟩ _ ⟨n, hn⟩ _ ↦ by
    subst hm hn; exact annihilMode_comm m n

section AnnihilEval

open scoped IsMulCommutative

private def annihilEvalAlgHom (q n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] annihilSubalgebra :=
  MvPolynomial.aeval fun i : Fin n ↦
    (1 / (Real.sqrt q : ℂ)) •
      (⟨annihilMode ⟨i.1 + 1, Nat.succ_pos _⟩, Algebra.subset_adjoin ⟨_, rfl⟩⟩ :
        annihilSubalgebra)

private lemma list_ofFn_prod_eq_fin_prod {M : Type*} [CommMonoid M] :
    ∀ {n : ℕ} (f : Fin n → M), (List.ofFn f).prod = ∏ i : Fin n, f i
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_ofFn_prod_eq_fin_prod]

/-- Evaluate a real polynomial `P ∈ ℝ[x_1, ..., x_n]` at `(a_1 / √q, ..., a_n / √q)` on
`VirtualFockCore` (meaningful for `1 ≤ q` to avoid totalized division by `0`). -/
def evalTransitionAnnihil (q : ℕ) {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Module.End ℂ VirtualFockCore :=
  ∑ d ∈ P.support, (P.coeff d : ℂ) • (List.ofFn fun i : Fin n ↦
    ((1 / (Real.sqrt q : ℂ)) • annihilMode ⟨i.1 + 1, Nat.succ_pos _⟩) ^ d i).prod

/-- Unfolding lemma for `evalTransitionAnnihil`. -/
theorem evalTransitionAnnihil_def (q : ℕ) {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    evalTransitionAnnihil q P = ∑ d ∈ P.support, (P.coeff d : ℂ) • (List.ofFn fun i : Fin n ↦
      ((1 / (Real.sqrt q : ℂ)) • annihilMode ⟨i.1 + 1, Nat.succ_pos _⟩) ^ d i).prod := by
  rfl

private lemma evalTransitionAnnihil_eq_algHom (q : ℕ) {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    evalTransitionAnnihil q P =
      annihilSubalgebra.val (annihilEvalAlgHom q n (MvPolynomial.map Complex.ofRealHom P)) := by
  conv_rhs => rw [P.as_sum, map_sum, map_sum, map_sum]
  rw [evalTransitionAnnihil_def]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  have ha : MvPolynomial.map Complex.ofRealHom (MvPolynomial.monomial d (P.coeff d)) =
      (P.coeff d : ℂ) • MvPolynomial.monomial d (1 : ℂ) := by
    rw [map_monomial, smul_monomial, smul_eq_mul, mul_one]; rfl
  rw [ha, map_smul, map_smul, annihilEvalAlgHom, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← list_ofFn_prod_eq_fin_prod, map_list_prod,
    List.map_ofFn]
  congr 1

/-- Evaluation of `0` vanishes. -/
@[simp] theorem evalTransitionAnnihil_zero (q : ℕ) {n : ℕ} :
    evalTransitionAnnihil q (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  simp [evalTransitionAnnihil_eq_algHom]
/-- Evaluation of `1` gives the identity operator. -/
@[simp] theorem evalTransitionAnnihil_one (q : ℕ) {n : ℕ} :
    evalTransitionAnnihil q (1 : MvPolynomial (Fin n) ℝ) = 1 := by
  simp [evalTransitionAnnihil_eq_algHom]
/-- Evaluation of a constant polynomial `C r` gives `(r : ℂ) • 1`. -/
@[simp] theorem evalTransitionAnnihil_C (q : ℕ) {n : ℕ} (r : ℝ) :
    evalTransitionAnnihil q (C r : MvPolynomial (Fin n) ℝ) = (r : ℂ) • 1 := by
  rw [evalTransitionAnnihil_eq_algHom, map_C, annihilEvalAlgHom, aeval_C,
    Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl
/-- Evaluation of a coordinate `X i` gives `(1 / √q) • a_{i+1}`. -/
@[simp] theorem evalTransitionAnnihil_X (q : ℕ) {n : ℕ} (i : Fin n) :
    evalTransitionAnnihil q (X i : MvPolynomial (Fin n) ℝ) =
      (1 / (Real.sqrt q : ℂ)) • annihilMode ⟨i.1 + 1, Nat.succ_pos _⟩ := by
  simp [evalTransitionAnnihil_eq_algHom, annihilEvalAlgHom]
/-- Additivity of `evalTransitionAnnihil`. -/
theorem evalTransitionAnnihil_add (q : ℕ) {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) :
    evalTransitionAnnihil q (P + Q) =
      evalTransitionAnnihil q P + evalTransitionAnnihil q Q := by
  simp only [evalTransitionAnnihil_eq_algHom, map_add]
/-- Multiplicativity of `evalTransitionAnnihil` (using pairwise commutativity of `annihilMode`).
-/
theorem evalTransitionAnnihil_mul (q : ℕ) {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) :
    evalTransitionAnnihil q (P * Q) =
      evalTransitionAnnihil q P * evalTransitionAnnihil q Q := by
  simp only [evalTransitionAnnihil_eq_algHom, map_mul]
/-- Scalar compatibility of `evalTransitionAnnihil`. -/
theorem evalTransitionAnnihil_smul (q : ℕ) {n : ℕ} (r : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    evalTransitionAnnihil q (r • P) = (r : ℂ) • evalTransitionAnnihil q P := by
  rw [smul_eq_C_mul, evalTransitionAnnihil_mul, evalTransitionAnnihil_C, smul_mul_assoc, one_mul]
/-- Power compatibility of `evalTransitionAnnihil`. -/
theorem evalTransitionAnnihil_pow (q : ℕ) {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    evalTransitionAnnihil q (P ^ k) = evalTransitionAnnihil q P ^ k := by
  simp only [evalTransitionAnnihil_eq_algHom, map_pow]
/-- Sum compatibility of `evalTransitionAnnihil`. -/
theorem evalTransitionAnnihil_sum {ι : Type*} (q : ℕ) {n : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    evalTransitionAnnihil q (∑ i ∈ s, f i) = ∑ i ∈ s, evalTransitionAnnihil q (f i) := by
  simp only [evalTransitionAnnihil_eq_algHom, map_sum]

private def mkPNat (k : ℕ) (hk : 0 < k) : ℕ+ := ⟨k, hk⟩
private def partToPNatList {n : ℕ} (mu : n.Partition) : List ℕ+ :=
  (mu.parts.sort (· ≤ ·)).pmap mkPNat fun _ hk ↦ mu.parts_pos ((Multiset.mem_sort _).mp hk)
private lemma map_pmap_pnat : ∀ (L : List ℕ) (h : ∀ k ∈ L, 0 < k),
    (L.pmap mkPNat h).map (fun m : ℕ+ ↦ (m : ℕ)) = L
  | [], _ => rfl
  | a :: L, h => by
    rw [List.pmap_cons, List.map_cons, map_pmap_pnat L fun k hk ↦ h k (List.mem_cons_of_mem a hk)]
    rfl
private lemma partToPNatList_map_coe {n : ℕ} (mu : n.Partition) :
    ((partToPNatList mu).map (fun m : ℕ+ ↦ (m : ℕ)) : Multiset ℕ) = mu.parts := by
  rw [partToPNatList, map_pmap_pnat, Multiset.sort_eq]
private lemma partToPNatList_sum {n : ℕ} (mu : n.Partition) :
    ((partToPNatList mu).map (fun m : ℕ+ ↦ (m : ℕ))).sum = n := by
  simpa using (congrArg Multiset.sum (partToPNatList_map_coe mu)).trans mu.parts_sum
private lemma list_prod_smul_const {A : Type*} [Ring A] [Algebra ℂ A]
    (c : ℂ) : ∀ (L : List A), (L.map (c • ·)).prod = c ^ L.length • L.prod
  | [] => by simp
  | a :: L => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, List.length_cons,
      list_prod_smul_const c L, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']

private lemma evalTransitionAnnihil_psumPartPoly (q : ℕ) {n : ℕ} (mu : n.Partition) :
    evalTransitionAnnihil q (psumPartPoly mu) =
      (1 / (Real.sqrt q : ℂ)) ^ (partToPNatList mu).length •
        prodAnnihil (partToPNatList mu) := by
  rw [evalTransitionAnnihil_eq_algHom, psumPartPoly_def, ← partToPNatList_map_coe mu,
    ← Multiset.map_coe, Multiset.map_map, Multiset.map_coe, Multiset.prod_coe,
    map_list_prod, map_list_prod, List.map_map, List.map_map]
  have hmap : (partToPNatList mu).map ((⇑(annihilEvalAlgHom q n) ∘ ⇑(map Complex.ofRealHom)) ∘
      ((fun k ↦ if hk : 0 < k ∧ k ≤ n then (X ⟨k - 1, by omega⟩ : MvPolynomial (Fin n) ℝ)
        else 1) ∘ fun m : ℕ+ ↦ (m : ℕ))) =
      (partToPNatList mu).map fun m : ℕ+ ↦
        (1 / (Real.sqrt q : ℂ)) • (⟨annihilMode m, Algebra.subset_adjoin ⟨_, rfl⟩⟩ :
          annihilSubalgebra) := by
    refine List.map_congr_left fun m hm ↦ ?_
    have hmem : (m : ℕ) ∈ mu.parts := by
      rw [← partToPNatList_map_coe mu]; exact Multiset.mem_coe.mpr (List.mem_map_of_mem hm)
    have hle : (m : ℕ) ≤ n := Nat.Partition.le_of_mem_parts hmem
    have hm_eq : (⟨(m : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = m :=
      Subtype.ext (Nat.sub_add_cancel m.pos)
    simp only [Function.comp_apply, m.pos, hle, and_self, ↓reduceDIte, map_X, annihilEvalAlgHom,
      aeval_X, hm_eq]
  rw [hmap, map_list_prod, List.map_map, prodAnnihil_def]
  have hsmul := list_prod_smul_const (1 / (Real.sqrt q : ℂ)) ((partToPNatList mu).map annihilMode)
  rw [List.map_map, List.length_map] at hsmul; exact hsmul

end AnnihilEval

private lemma mem_momentumSubspaceInt_of_coreKet {f : Module.End ℂ VirtualFockCore} {M s : ℤ}
    (hf : ∀ p : ℕ+ →₀ ℕ, (momentumWeight p : ℤ) = M →
      toFock (f (coreKet p)) ∈ momentumSubspaceInt (M + s))
    {x : VirtualFockCore} (hx : toFock x ∈ momentumSubspaceInt M) :
    toFock (f x) ∈ momentumSubspaceInt (M + s) := by
  rw [mem_momentumSubspaceInt_iff] at hx; rw [← sum_coreBasis_repr x, map_sum, map_sum]
  exact Submodule.sum_mem _ fun p hp ↦ by
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _ (hf p (hx p (Finsupp.mem_support_iff.mp hp)))

/-- Momentum lowering by `annihilMode n`: `a_n ℋ(M) ⊆ ℋ(M - n)`. -/
theorem annihilMode_mem_momentumSubspaceInt (n : ℕ+) (M : ℤ) {x : VirtualFockCore}
    (hx : toFock x ∈ momentumSubspaceInt M) :
    toFock (annihilMode n x) ∈ momentumSubspaceInt (M - n) := by
  rw [sub_eq_add_neg]; refine mem_momentumSubspaceInt_of_coreKet (fun p hp ↦ ?_) hx
  rw [annihilMode_coreKet]; split_ifs with hn
  · simp
  · rw [map_smul]; refine Submodule.smul_mem _ _ ((mem_momentumSubspaceInt_iff _ _).mpr ?_)
    intro q hq; have hq0 : q = p - Finsupp.single n 1 := by
      by_contra hne; apply hq
      rw [← coreBasis_apply, coreBasis.repr_self, Finsupp.single_eq_of_ne hne]
    have := momentumWeight_sub_single hn; subst hq0; omega

/-- Momentum lowering by `prodAnnihil J`: `∏_{n ∈ J} a_n` lowers momentum by `∑_{n ∈ J} n`. -/
theorem prodAnnihil_mem_momentumSubspaceInt :
    ∀ (J : List ℕ+) {M : ℤ} {x : VirtualFockCore}, toFock x ∈ momentumSubspaceInt M →
      toFock (prodAnnihil J x) ∈
        momentumSubspaceInt (M - ((J.map fun m : ℕ+ ↦ (m : ℕ)).sum : ℤ))
  | [], _, _, hx => by simpa using hx
  | n :: J', M, x, hx => by
    rw [prodAnnihil_cons, mul_apply_eq_comp]
    simpa [sub_sub, add_comm] using
      annihilMode_mem_momentumSubspaceInt n _ (prodAnnihil_mem_momentumSubspaceInt J' hx)

private lemma inner_fockVac_eq_zero_of_mem_momentumSubspaceInt_ne_zero {M : ℤ} (hM : M ≠ 0)
    {x : VirtualFockCore} (hx : toFock x ∈ momentumSubspaceInt M) :
    ⟪fockVac, toFock x⟫_ℂ = 0 := by
  have hrep : coreBasis.repr x 0 = 0 := by
    by_contra h0
    have := (mem_momentumSubspaceInt_iff M x).mp hx 0 h0
    simp at this; exact hM this.symm
  have hvac : fockVac = toFock (coreKet 0) := (toFock_coreKet 0).symm
  rw [hvac, inner_toFock_eq, ← coreBasis_apply, coreBasis.repr_self,
    Finsupp.sum_single_index (by simp), map_one, one_mul, hrep]

private def sortPart {N : ℕ} (k : Fin N → ℕ) : OrdPartition N where
  toFun := k ∘ Tuple.sort k
  monotone' := Tuple.monotone_sort k

private lemma sortPart_comp_perm {N : ℕ} (lam : OrdPartition N) (σ : Equiv.Perm (Fin N)) :
    sortPart (lam ∘ σ) = lam :=
  OrdPartition.ext ((Tuple.comp_perm_comp_sort_eq_comp_sort).trans
    (by rw [Tuple.sort_eq_refl_iff_monotone.mpr lam.monotone]; rfl))

private lemma sortPart_domLE_rootPart {q N : ℕ} {k : Fin N → ℕ} {b : OrdPartition N}
    {τ : Equiv.Perm (Fin N)}
    (hne : ⟪fockVac, toFock (wProdWith q N (fun j ↦ (k j : ℤ))
      (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ ≠ 0) :
    sortPart k ⪯ rootPart q N b := by
  let σ := Tuple.sort k; let τ' := τ * σ
  have hne' : ⟪fockVac, toFock (wProdWith q N (fun j ↦ (sortPart k j : ℤ))
      (fun j ↦ (b (τ' j) : ℤ)) coreVac)⟫_ℂ ≠ 0 := by
    intro h0; apply hne
    rw [wProdWith_perm q N _ _ σ, LinearMap.smul_apply, map_smul, inner_smul_right]
    have h1 : (fun j : Fin N ↦ (k j : ℤ)) ∘ σ = fun j ↦ (sortPart k j : ℤ) := rfl
    have h2 : (fun j : Fin N ↦ (b (τ j) : ℤ)) ∘ σ = fun j ↦ (b (τ' j) : ℤ) := rfl
    rw [h1, h2, h0, mul_zero]
  rw [wProdWith_def] at hne'
  obtain ⟨_, _, hsuf, htot⟩ := wProd_inner_coreVac_eq_zero_of_not_dom q _ hne'
  refine ⟨?_, fun s ↦ ?_⟩
  · have hsum_q := sum_mul_val_fin q N
    have h1 : ∑ j : Fin N, ((sortPart k j : ℤ) - (b (τ' j) : ℤ)) =
        ((sortPart k).weight : ℤ) - (b.weight : ℤ) := by
      rw [Finset.sum_sub_distrib, OrdPartition.weight_def, OrdPartition.weight_def,
        Nat.cast_sum, Nat.cast_sum, Equiv.sum_comp τ' (fun j ↦ (b j : ℤ))]
    rw [int_mul_sub_one_div_two] at htot
    have hr : ((rootPart q N b).weight : ℤ) =
        (b.weight : ℤ) + (q : ℤ) * ((N * (N - 1) / 2 : ℕ) : ℤ) := by
      simp only [OrdPartition.weight_def, rootPart_apply, Nat.cast_sum, Nat.cast_add,
        Nat.cast_mul, Finset.sum_add_distrib, hsum_q, int_mul_sub_one_div_two]; ring
    exact Int.ofNat.inj (by linarith : ((sortPart k).weight : ℤ) = ((rootPart q N b).weight : ℤ))
  · have hs := hsuf s; rw [Finset.sum_sub_distrib, sub_le_iff_le_add] at hs
    have hble : ∑ j ∈ Finset.Ici s, (b (τ' j) : ℤ) ≤ ∑ j ∈ Finset.Ici s, (b j : ℤ) := by
      exact_mod_cast by
        rw [← Finset.sum_image (f := b.toFun) (fun a _ c _ h ↦ τ'.injective h)]
        exact sum_subset_le_suffix_of_monotone b.toFun b.monotone s _
          (Finset.card_image_of_injective _ τ'.injective)
    have hle : (∑ j ∈ Finset.Ici s, (sortPart k j : ℤ)) ≤
        (∑ j ∈ Finset.Ici s, ((q : ℤ) * j.1 + (b j : ℤ))) := by
      rw [Finset.sum_add_distrib]; exact hs.trans (add_le_add_right hble _)
    exact_mod_cast (by simpa [rootPart_apply] using hle :
      (∑ j ∈ Finset.Ici s, (sortPart k j : ℤ)) ≤
        ∑ j ∈ Finset.Ici s, ((rootPart q N b j : ℕ) : ℤ))

/-- Vanishing condition for shifted matrix-product expectation values:
nonvanishing `⟨0 | W(λ, b_τ) | 0⟩` forces `λ ⪯ λ^{(q)}_N(b)`. -/
theorem wProdWith_inner_eq_zero_of_not_dom (q N : ℕ) (b lam : OrdPartition N)
    (τ : Equiv.Perm (Fin N))
    (hne : ⟪fockVac, toFock (wProdWith q N (fun j ↦ (lam j : ℤ))
      (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ ≠ 0) :
    lam ⪯ rootPart q N b := by
  have h := sortPart_domLE_rootPart hne
  rwa [show sortPart lam.toFun = lam from by simpa using sortPart_comp_perm lam 1] at h

end WWithBAndBoundaryAnnihil

section RootStatesTheorem

/-- Expansion coefficient `w_b(λ) = (1 / M(b)!) ∑_{τ ∈ S_N} ⟨0 | W(λ, b_τ) | 0⟩`. -/
def wCoeff (q : ℕ) {N : ℕ} (b lam : OrdPartition N) : ℂ :=
  (1 / (b.occFact : ℂ)) * ∑ τ : Equiv.Perm (Fin N),
    ⟪fockVac, toFock (wProdWith q N (fun j ↦ (lam j : ℤ))
      (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ

/-- Unfolding lemma for `wCoeff`. -/
theorem wCoeff_def (q : ℕ) {N : ℕ} (b lam : OrdPartition N) :
    wCoeff q b lam = (1 / (b.occFact : ℂ)) * ∑ τ : Equiv.Perm (Fin N),
      ⟪fockVac, toFock (wProdWith q N (fun j ↦ (lam j : ℤ))
        (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ := by rfl

/-- Coefficients `w_b(λ)` vanish outside the dominance interval `λ ⪯ λ^{(q)}_N(b)`. -/
theorem wCoeff_eq_zero_of_not_dom (q : ℕ) {N : ℕ} {b lam : OrdPartition N}
    (hndom : ¬ (lam ⪯ rootPart q N b)) : wCoeff q b lam = 0 := by
  rw [wCoeff_def, Finset.sum_eq_zero (fun τ _ ↦ by
    by_contra hne; exact hndom (wProdWith_inner_eq_zero_of_not_dom q N b lam τ hne)), mul_zero]

private lemma sum_perm_wCoeff_eq_filter_sort (q N : ℕ) (b lam : OrdPartition N)
    (hwt : lam.weight = q * (N * (N - 1) / 2) + b.weight) :
    (wCoeff q b lam / (lam.occFact : ℂ)) •
      (∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
        ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam j) =
    ∑ k ∈ (Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2) + b.weight)).filter
        (fun k ↦ sortPart k = lam),
      ((1 / (b.occFact : ℂ)) * ∑ τ : Equiv.Perm (Fin N),
        ⟪fockVac, toFock (wProdWith q N (fun j ↦ (k j : ℤ))
          (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ) •
        ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
  let S := Finset.piAntidiag (Finset.univ : Finset (Fin N)) (q * (N * (N - 1) / 2) + b.weight)
  let c : (Fin N → ℕ) → ℂ := fun k ↦ (1 / (b.occFact : ℂ)) * ∑ τ : Equiv.Perm (Fin N),
    ⟪fockVac, toFock (wProdWith q N (fun j ↦ (k j : ℤ)) (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ
  let F : (Fin N → ℕ) → MvPolynomial (Fin N) ℂ := fun k ↦
    c k • ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i
  let g : Equiv.Perm (Fin N) → (Fin N → ℕ) := fun σ j ↦ lam (σ.symm j)
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
      g σ ∈ S.filter (fun k ↦ sortPart k = lam) := fun σ _ ↦ by
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, sortPart_comp_perm lam σ.symm⟩
    rw [Equiv.sum_comp σ.symm lam.toFun]; exact hwt
  have hc_perm (σ : Equiv.Perm (Fin N)) :
      c (g σ) = (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) * wCoeff q b lam := by
    simp only [c, g, wCoeff_def]
    have hsum : (∑ τ : Equiv.Perm (Fin N), ⟪fockVac, toFock (wProdWith q N
        (fun j ↦ (lam (σ.symm j) : ℤ)) (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ) =
        (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) * ∑ τ : Equiv.Perm (Fin N),
          ⟪fockVac, toFock (wProdWith q N (fun j ↦ (lam j : ℤ))
            (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ := by
      rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ ↦ ?_
      have hp := wProdWith_perm q N (fun j ↦ (lam (σ.symm j) : ℤ)) (fun j ↦ (b (τ j) : ℤ)) σ
      rw [show (fun j : Fin N ↦ (lam (σ.symm j) : ℤ)) ∘ σ = fun j ↦ (lam j : ℤ) from
          funext fun j ↦ by simp,
        show (fun j : Fin N ↦ (b (τ j) : ℤ)) ∘ σ = fun j ↦ (b ((τ * σ) j) : ℤ) from rfl] at hp
      rw [hp, LinearMap.smul_apply, map_smul, inner_smul_right]; rfl
    rw [hsum]; ring
  have hL : (wCoeff q b lam / (lam.occFact : ℂ)) •
        (∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
          ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam j) =
      ∑ σ : Equiv.Perm (Fin N), (lam.occFact : ℂ)⁻¹ • F (g σ) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod : (∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam j) =
        ∏ j : Fin N, (X j : MvPolynomial (Fin N) ℂ) ^ lam (σ.symm j) := by
      rw [← Equiv.prod_comp σ fun j ↦ (X j : MvPolynomial (Fin N) ℂ) ^ lam (σ.symm j)]; simp
    simp only [F, hprod, smul_smul, hc_perm σ, div_eq_mul_inv]; congr 1; ring
  rw [hL, ← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsort : sortPart k = lam := (Finset.mem_filter.mp hk).2
  let τ₀ : Equiv.Perm (Fin N) := Tuple.sort k
  have hτ₀ : g τ₀ = k := funext fun j ↦ by
    change lam (τ₀.symm j) = k j; rw [← hsort]; exact congrArg k (τ₀.apply_symm_apply j)
  have hcard :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ g σ = k)).card = lam.occFact := by
    rw [← card_perm_stabilizer_eq_occFact lam, Fintype.card_subtype]
    refine Finset.card_bij (fun σ _ ↦ σ.symm * τ₀) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ Equiv.symm_bijective.injective (mul_right_cancel h)) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hσ ⊢; refine ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩
      change lam (σ.symm (τ₀ j)) = lam j
      have h1 := congrFun hσ.2 (τ₀ j); dsimp [g] at h1
      rw [h1, ← hτ₀]; exact congrArg lam (τ₀.symm_apply_apply j)
    · refine ⟨τ₀ * π⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩,
        by ext j; simp [← Equiv.Perm.inv_def]⟩
      change lam ((τ₀ * π⁻¹).symm j) = k j
      have h1 : (τ₀ * π⁻¹).symm j = π (τ₀.symm j) := by
        simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
      have h2 := congrFun (Finset.mem_filter.mp hπ).2 (τ₀.symm j); dsimp at h2
      rw [h1, h2, ← hτ₀]
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr lam.occFact_pos.ne'), one_smul]

private lemma monomialSymm_mul_vandermonde_piAntidiag (q N : ℕ) (b : OrdPartition N) :
    monomialSymm N ℂ b *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) •
        ∑ k ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2) + b.weight),
          ((1 / (b.occFact : ℂ)) * ∑ τ : Equiv.Perm (Fin N),
            ⟪fockVac, toFock (wProdWith q N (fun j ↦ (k j : ℤ))
              (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ) •
            ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
  have hvand : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) •
        ∑ m ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2)),
          ⟪fockVac, toFock (wProd q (fun i ↦ (m i : ℤ)) coreVac)⟫_ℂ •
            ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ m i := by
    have h0 := psum_mul_vandermonde_eq_mps q N []
    simp only [List.map_nil, List.prod_nil, one_mul, List.sum_nil, add_zero, prodAnnihil_nil,
      one_apply_eq_self] at h0
    rw [h0, Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [wListProd_shifted_eq_wProd, LinearMap.smul_apply, map_smul, inner_smul_right, smul_smul]
  have hm : monomialSymm N ℂ b = (1 / (b.occFact : ℂ)) •
      ∑ τ : Equiv.Perm (Fin N), ∏ j : Fin N, (X j : MvPolynomial (Fin N) ℂ) ^ b (τ j) := by
    rw [monomialSymm_eq_inv_occFact_smul_sum]; congr 1
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin N))) _ _ fun τ ↦ ?_
    change (∏ j : Fin N, (X (τ j) : MvPolynomial (Fin N) ℂ) ^ b j) =
      ∏ j : Fin N, (X j : MvPolynomial (Fin N) ℂ) ^ b (τ.symm j)
    rw [← Equiv.prod_comp τ fun j ↦ (X j : MvPolynomial (Fin N) ℂ) ^ b (τ.symm j)]; simp
  have hshift (τ : Equiv.Perm (Fin N)) :
      (∏ j : Fin N, (X j : MvPolynomial (Fin N) ℂ) ^ b (τ j)) *
        ∑ m ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2)),
          ⟪fockVac, toFock (wProd q (fun i ↦ (m i : ℤ)) coreVac)⟫_ℂ •
            ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ m i =
      ∑ k ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2) + b.weight),
        ⟪fockVac, toFock (wProdWith q N (fun j ↦ (k j : ℤ))
          (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ •
          ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
    rw [Finset.mul_sum]; symm
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2) + b.weight))
      (fun k ↦ ∀ i : Fin N, b (τ i) ≤ k i)]
    have hzero : ∑ k ∈ (Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2) + b.weight)).filter
        (fun k ↦ ¬ ∀ i : Fin N, b (τ i) ≤ k i),
        ⟪fockVac, toFock (wProdWith q N (fun j ↦ (k j : ℤ))
          (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ •
          ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        obtain ⟨i, hi⟩ := not_forall.mp (Finset.mem_filter.mp hk).2
        have hw0 : ⟪fockVac, toFock (wProdWith q N (fun j ↦ (k j : ℤ))
            (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ = 0 := by
          by_contra hne
          obtain ⟨hnn, _, _, _⟩ := wProd_inner_coreVac_eq_zero_of_not_dom q _ hne
          have := hnn i; dsimp only at this; omega
        simp [hw0]
    rw [hzero, add_zero]
    refine Finset.sum_bij' (fun k _ j ↦ k j - b (τ j)) (fun m _ j ↦ m j + b (τ j))
      (fun k hk ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_)
      (fun _ _ ↦ funext fun j ↦ Nat.add_sub_cancel _ _) (fun k hk ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk; rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have hsub : ∑ j : Fin N, (k j - b (τ j)) + ∑ j : Fin N, b (τ j) = ∑ j : Fin N, k j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hk.2 j)
      have hb : ∑ j : Fin N, b (τ j) = b.weight := Equiv.sum_comp τ b.toFun
      have hk1 : ∑ j : Fin N, k j = q * (N * (N - 1) / 2) + b.weight := hk.1.1
      omega
    · rw [Finset.mem_piAntidiag] at hm; rw [Finset.mem_filter, Finset.mem_piAntidiag]
      refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, fun i ↦ Nat.le_add_left _ _⟩
      rw [Finset.sum_add_distrib, hm.1, Equiv.sum_comp τ b.toFun]; rfl
    · exact funext fun j ↦ Nat.sub_add_cancel ((Finset.mem_filter.mp hk).2 j)
    · have hle := (Finset.mem_filter.mp hk).2
      have hsub : (fun j : Fin N ↦ ((k j - b (τ j) : ℕ) : ℤ)) =
          fun j ↦ (k j : ℤ) - (b (τ j) : ℤ) := funext fun j ↦ by rw [Nat.cast_sub (hle j)]
      have hprod : (∏ j : Fin N, (X j : MvPolynomial (Fin N) ℂ) ^ b (τ j)) *
          ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ (k i - b (τ i)) =
          ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, Nat.add_sub_of_le (hle i)]
      rw [wProdWith_def, hsub, mul_smul_comm, hprod]
  rw [hm, hvand, smul_mul_assoc, mul_smul_comm, smul_comm (1 / (b.occFact : ℂ))]
  congr 1; rw [Finset.sum_mul]; simp_rw [hshift]; rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_smul, smul_smul]

/-- Main expansion of a monomial symmetric polynomial times the `q`-th Vandermonde power in
terms of shifted vertex-operator vacuum expectation values `wCoeff`. -/
theorem monomialSymm_mul_vandermonde_eq_mps_partitions (q N : ℕ) (b : OrdPartition N) :
    monomialSymm N ℂ b *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) •
        ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
          (wCoeff q b lam.1 / (lam.1.occFact : ℂ)) •
          ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
            ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam.1 j := by
  rw [monomialSymm_mul_vandermonde_piAntidiag]
  refine congrArg ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) • ·) ?_; symm
  have hwt (lam : { lam : OrdPartition N // lam ⪯ rootPart q N b }) :
      lam.1.weight = q * (N * (N - 1) / 2) + b.weight := by
    rw [lam.2.1, OrdPartition.weight_def]
    have h := (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) N).trans (Finset.sum_range_id N)
    simp_rw [rootPart_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h]; rfl
  rw [Finset.sum_congr rfl fun lam _ ↦ sum_perm_wCoeff_eq_filter_sort q N b lam.1 (hwt lam),
    ← Finset.sum_biUnion fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      hxy (Subtype.ext ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2))]
  refine Finset.sum_subset (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
    fun k hkS hkU ↦ ?_
  by_cases hne0 : (1 / (b.occFact : ℂ)) * ∑ τ : Equiv.Perm (Fin N),
      ⟪fockVac, toFock (wProdWith q N (fun j ↦ (k j : ℤ))
        (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ = 0
  · rw [hne0, zero_smul]
  · exfalso; apply hkU; rw [Finset.mem_biUnion]
    have hne_sum : ∑ τ : Equiv.Perm (Fin N), ⟪fockVac, toFock (wProdWith q N
        (fun j ↦ (k j : ℤ)) (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ ≠ 0 := fun h0 ↦
      hne0 (by rw [h0, mul_zero])
    obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
    exact ⟨⟨sortPart k, sortPart_domLE_rootPart hτ⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hkS, rfl⟩⟩

private lemma transitionPoly_mul_vandermonde_piAntidiag {q : ℕ} (hq : 1 ≤ q) (N : ℕ)
    (b : OrdPartition N) :
    monomialSymm N ℂ b *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) •
        ∑ k ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2) + b.weight),
          ⟪fockVac, toFock (evalTransitionAnnihil q (transitionPoly b)
            (wProd q (fun i ↦ (k i : ℤ)) coreVac))⟫_ℂ •
            ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
  have hsqrt : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hq)).ne'
  rw [← aeval_psum_transitionPoly_complex b, transitionPoly_def, transitionPolyOfNatPart_def,
    map_sum, map_sum, Finset.sum_mul]
  have hterm (mu : b.weight.Partition) :
      MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin N) ℂ (i.1 + 1))
          (MvPolynomial.map Complex.ofRealHom (psumPartPoly mu)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
        (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) •
          ∑ k ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2) + b.weight),
            ⟪fockVac, toFock (evalTransitionAnnihil q (psumPartPoly mu)
              (wProd q (fun i ↦ (k i : ℤ)) coreVac))⟫_ℂ •
              ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i := by
    let J := partToPNatList mu
    have hcomp : (MvPolynomial.aeval fun i : Fin b.weight ↦
          MvPolynomial.psum (Fin N) ℂ (i.1 + 1)).toRingHom.comp
          (MvPolynomial.map Complex.ofRealHom) =
        (MvPolynomial.map Complex.ofRealHom).comp
          (MvPolynomial.aeval fun i : Fin b.weight ↦
            MvPolynomial.psum (Fin N) ℝ (i.1 + 1)).toRingHom := by
      ext x <;> simp [MvPolynomial.psum, map_sum]
    have hpa : MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin N) ℂ (i.1 + 1))
        (MvPolynomial.map Complex.ofRealHom (psumPartPoly mu)) =
        (J.map fun m : ℕ+ ↦ MvPolynomial.psum (Fin N) ℂ (m : ℕ)).prod := by
      have h := congrArg (fun φ ↦ φ (psumPartPoly mu)) hcomp
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      rw [h, aeval_psum_psumPartPoly]
      have hmap : MvPolynomial.map Complex.ofRealHom (MvPolynomial.psumPart (Fin N) ℝ mu) =
          MvPolynomial.psumPart (Fin N) ℂ mu := by
        rw [MvPolynomial.psumPart, MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map]
        exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ by
          simp [MvPolynomial.psum, map_sum, map_pow])
      rw [hmap, MvPolynomial.psumPart, ← partToPNatList_map_coe mu, ← Multiset.map_coe,
        Multiset.map_map, Multiset.map_coe, Multiset.prod_coe]; rfl
    have hmps := congrArg ((1 / (Real.sqrt q : ℂ)) ^ J.length • ·)
      (psum_mul_vandermonde_eq_mps q N J)
    have hL : (1 / (Real.sqrt q : ℂ)) ^ J.length •
        ((J.map fun n : ℕ+ ↦ (Real.sqrt q : ℂ) • MvPolynomial.psum (Fin N) ℂ (n : ℕ)).prod *
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
        (J.map fun n : ℕ+ ↦ MvPolynomial.psum (Fin N) ℂ (n : ℕ)).prod *
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q := by
      rw [← smul_mul_assoc, ← List.length_map (f := fun n : ℕ+ ↦
          (Real.sqrt q : ℂ) • MvPolynomial.psum (Fin N) ℂ (n : ℕ)),
        ← list_prod_smul_const, List.map_map]
      congr 1; refine congrArg List.prod (List.map_congr_left fun m _ ↦ ?_)
      simp only [Function.comp_apply, smul_smul, one_div, inv_mul_cancel₀ hsqrt, one_smul]
    rw [hL, partToPNatList_sum mu, Finset.smul_sum] at hmps
    rw [hpa, hmps, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [evalTransitionAnnihil_psumPartPoly, wListProd_shifted_eq_wProd]
    simp only [LinearMap.smul_apply, map_smul, inner_smul_right, smul_smul]; congr 1; ring
  let c (mu : b.weight.Partition) : ℝ :=
    (TauCeti.psumPartBasis (Fin b.weight) ℝ
      (by simp : b.weight ≤ Fintype.card (Fin b.weight))).repr
      ⟨MvPolynomial.msymm (Fin b.weight) ℝ (b.toNatPartition rfl),
        TauCeti.msymm_mem_symmetricHomogeneousSubmodule _⟩ mu
  have hsum_lhs : ∑ mu : b.weight.Partition,
      MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin N) ℂ (i.1 + 1))
        (MvPolynomial.map Complex.ofRealHom (c mu • psumPartPoly mu)) *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      ∑ mu : b.weight.Partition, (c mu : ℂ) •
        (MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin N) ℂ (i.1 + 1))
          (MvPolynomial.map Complex.ofRealHom (psumPartPoly mu)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q)) :=
    Finset.sum_congr rfl fun mu _ ↦ by
      rw [smul_eq_C_mul, map_mul, map_C, map_mul, aeval_C, ← Algebra.smul_def, smul_mul_assoc]
      rfl
  change (∑ mu : b.weight.Partition, MvPolynomial.aeval _
      (MvPolynomial.map Complex.ofRealHom (c mu • psumPartPoly mu)) * _) = _
  rw [hsum_lhs]; simp_rw [hterm, smul_comm _ ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)))]
  rw [← Finset.smul_sum]; congr 1; simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [smul_smul]; rw [← Finset.sum_smul]; congr 1
  rw [evalTransitionAnnihil_sum, LinearMap.coe_sum, Finset.sum_apply, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun mu _ ↦ by
    rw [evalTransitionAnnihil_smul, LinearMap.smul_apply, map_smul, inner_smul_right]

/-- Boundary-annihilation representation of `w_b(λ)` for `1 ≤ q`:
`w_b(λ) = ⟨0 | Pol_b(a₁/√q, ..., a_{|b|}/√q) W(λ) | 0⟩`. -/
theorem wCoeff_eq_transitionPoly {q N : ℕ} (hq : 1 ≤ q) (b lam : OrdPartition N) :
    wCoeff q b lam = ⟪fockVac, toFock (evalTransitionAnnihil q (transitionPoly b)
      (wProd q (fun j ↦ (lam j : ℤ)) coreVac))⟫_ℂ := by
  by_cases hwt : lam.weight = q * (N * (N - 1) / 2) + b.weight
  · have heq := (monomialSymm_mul_vandermonde_piAntidiag q N b).symm.trans
      (transitionPoly_mul_vandermonde_piAntidiag hq N b)
    have hsign : (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
    let d : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm lam.toFun
    have hcoeff := congrArg (fun p ↦ p.coeff d) heq
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum] at hcoeff
    have hd_mem : lam.toFun ∈ Finset.piAntidiag Finset.univ (q * (N * (N - 1) / 2) + b.weight) :=
      Finset.mem_piAntidiag.mpr ⟨hwt, fun _ _ ↦ Finset.mem_univ _⟩
    have hmono (k : Fin N → ℕ) :
        (∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i).coeff d =
          if k = lam.toFun then 1 else 0 := by
      have hp : (∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ k i) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
      rw [hp, MvPolynomial.coeff_monomial]; split_ifs with h1 h2 h2
      · rfl
      · exact absurd (congrArg DFunLike.coe h1) h2
      · exact absurd (Finsupp.equivFunOnFinite.symm.injective.eq_iff.mpr h2) h1
      · rfl
    simp only [hmono, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hd_mem, ↓reduceIte]
      at hcoeff
    exact mul_left_cancel₀ hsign hcoeff
  · have hL : wCoeff q b lam = 0 := by
      rw [wCoeff_def]; convert mul_zero (1 / (b.occFact : ℂ))
      refine Finset.sum_eq_zero fun τ _ ↦ ?_; by_contra hne
      obtain ⟨_, _, _, htot⟩ := wProd_inner_coreVac_eq_zero_of_not_dom q _ hne
      have hsum : ∑ j : Fin N, ((lam j : ℤ) - (b (τ j) : ℤ)) =
          (lam.weight : ℤ) - (b.weight : ℤ) := by
        rw [Finset.sum_sub_distrib, OrdPartition.weight_def, OrdPartition.weight_def,
          Nat.cast_sum, Nat.cast_sum, Equiv.sum_comp τ (fun j ↦ (b j : ℤ))]
      rw [int_mul_sub_one_div_two] at htot
      change ∑ j : Fin N, ((lam j : ℤ) - (b (τ j) : ℤ)) = _ at htot
      rw [hsum] at htot
      apply hwt
      exact Nat.cast_injective (R := ℤ) (by rw [Nat.cast_add, Nat.cast_mul]; linarith)
    have hR : ⟪fockVac, toFock (evalTransitionAnnihil q (transitionPoly b)
        (wProd q (fun j ↦ (lam j : ℤ)) coreVac))⟫_ℂ = 0 := by
      rw [transitionPoly_def, transitionPolyOfNatPart_def, evalTransitionAnnihil_sum,
        LinearMap.coe_sum, Finset.sum_apply, map_sum, inner_sum]
      refine Finset.sum_eq_zero fun mu _ ↦ ?_
      rw [evalTransitionAnnihil_smul, LinearMap.smul_apply, map_smul, inner_smul_right,
        evalTransitionAnnihil_psumPartPoly, LinearMap.smul_apply, map_smul, inner_smul_right]
      have hmem := prodAnnihil_mem_momentumSubspaceInt (partToPNatList mu)
        (wProd_coreVac_mem_momentumSubspace q (fun j ↦ (lam j : ℤ)))
      rw [partToPNatList_sum mu] at hmem
      have hsum_q := sum_mul_val_fin q N; rw [int_mul_sub_one_div_two] at hsum_q
      have hM : (∑ j : Fin N, ((lam j : ℤ) - (q : ℤ) * j.1)) - (b.weight : ℤ) ≠ 0 := by
        rw [Finset.sum_sub_distrib, hsum_q]; intro h0; apply hwt
        have hlam : ∑ j : Fin N, (lam j : ℤ) = (lam.weight : ℤ) := by
          simp [OrdPartition.weight_def]
        rw [hlam] at h0
        exact Nat.cast_injective (R := ℤ) (by rw [Nat.cast_add, Nat.cast_mul]; linarith)
      rw [inner_fockVac_eq_zero_of_mem_momentumSubspaceInt_ne_zero hM hmem, mul_zero, mul_zero]
    exact hL.trans hR.symm

/-- Boundary-annihilation form of the main root-state expansion theorem for `1 ≤ q`. -/
theorem monomialSymm_mul_vandermonde_eq_transitionAnnihil {q N : ℕ} (hq : 1 ≤ q)
    (b : OrdPartition N) :
    monomialSymm N ℂ b *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) •
        ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b },
          (⟪fockVac, toFock (evalTransitionAnnihil q (transitionPoly b)
              (wProd q (fun j ↦ (lam.1 j : ℤ)) coreVac))⟫_ℂ /
            (lam.1.occFact : ℂ)) •
          ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
            ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam.1 j := by
  rw [monomialSymm_mul_vandermonde_eq_mps_partitions]
  refine congrArg ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) • ·) (Finset.sum_congr rfl fun lam _ ↦ ?_)
  rw [wCoeff_eq_transitionPoly hq b lam.1]

/-- Root-partition normalization `w_b(λ^{(q)}_N(b)) = 1`. -/
theorem wCoeff_rootPart (q N : ℕ) (b : OrdPartition N) :
    wCoeff q b (rootPart q N b) = 1 := by
  rw [wCoeff_def]
  have hterm (τ : Equiv.Perm (Fin N)) :
      ⟪fockVac, toFock (wProdWith q N (fun j ↦ (rootPart q N b j : ℤ))
        (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ =
      if b.toFun ∘ τ = b.toFun then 1 else 0 := by
    split_ifs with hτ
    · have h0 : (fun j : Fin N ↦ (rootPart q N b j : ℤ) - (b (τ j) : ℤ)) =
          fun j ↦ (rootPart q N 0 j : ℤ) := funext fun j ↦ by
        have hj := congrFun hτ j; simp only [Function.comp_apply] at hj; simp [rootPart_apply, hj]
      rw [wProdWith_def, h0]; exact wProd_root_normalization q N
    · by_contra hne
      let S := Finset.univ.filter fun j : Fin N ↦ b (τ j) ≠ b j
      have hS : S.Nonempty := by
        by_contra hem; apply hτ; funext j
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hem
        exact by simpa [S] using hem (Finset.mem_univ j)
      let j₀ := S.min' hS
      have hj₀_ne : b (τ j₀) ≠ b j₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
      have hlt_eq : ∀ j : Fin N, j < j₀ → b (τ j) = b j := fun j hj ↦ by
        by_contra hne'
        exact absurd (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩))
          (not_le_of_gt hj)
      have hj₀_gt : b j₀ < b (τ j₀) := by
        by_contra! hle
        have hlt : b (τ j₀) < b j₀ := lt_of_le_of_ne hle hj₀_ne
        let A := Finset.univ.filter fun i : Fin N ↦ b i ≤ b (τ j₀)
        let B := Finset.univ.filter fun i : Fin N ↦ b (τ i) ≤ b (τ j₀)
        have hsub : insert j₀ A ⊆ B := fun i hi ↦ by
          simp only [Finset.mem_insert, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
            at hi ⊢
          rcases hi with rfl | hi
          · exact le_rfl
          · have hij₀ : i < j₀ := by
              by_contra! hge; exact absurd (hi.trans_lt hlt) (not_lt_of_ge (b.monotone hge))
            rw [hlt_eq i hij₀]; exact hi
        have hcard_eq : A.card = B.card := by
          rw [← Fintype.card_subtype, ← Fintype.card_subtype]
          exact Fintype.card_congr
            { toFun := fun ⟨i, hi⟩ ↦ ⟨τ.symm i, by simpa [B] using hi⟩
              invFun := fun ⟨i, hi⟩ ↦ ⟨τ i, hi⟩
              left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (τ.apply_symm_apply _)
              right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (τ.symm_apply_apply _) }
        have hcard_lt := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [A, not_le_of_gt hlt]), hcard_eq] at hcard_lt
        omega
      rw [wProdWith_def] at hne
      obtain ⟨_, hpre, _, _⟩ := wProd_inner_coreVac_eq_zero_of_not_dom q _ hne
      have hpre₀ := hpre j₀
      have hsum_lt : ∑ j ∈ Finset.Iic j₀, ((rootPart q N b j : ℤ) - (b (τ j) : ℤ)) <
          ∑ j ∈ Finset.Iic j₀, (q : ℤ) * j.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr (le_refl j₀)),
          ← Finset.add_sum_erase (Finset.Iic j₀) (fun j : Fin N ↦ (q : ℤ) * j.1)
            (Finset.mem_Iic.mpr (le_refl j₀))]
        have hrest : ∑ j ∈ (Finset.Iic j₀).erase j₀, ((rootPart q N b j : ℤ) - (b (τ j) : ℤ)) =
            ∑ j ∈ (Finset.Iic j₀).erase j₀, (q : ℤ) * j.1 :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjj₀ := lt_of_le_of_ne (Finset.mem_Iic.mp (Finset.mem_erase.mp hj).2)
              (Finset.mem_erase.mp hj).1
            simp [rootPart_apply, hlt_eq j hjj₀]
        rw [hrest, add_lt_add_iff_right]; simp only [rootPart_apply, Nat.cast_add, Nat.cast_mul]
        omega
      omega
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
    card_perm_stabilizer_eq_occFact b, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr b.occFact_pos.ne')]

/-- For odd `q` (fermions), the antisymmetric monomial sum over permutations vanishes whenever
`λ` has repeated entries (`¬ StrictMono λ`). -/
theorem antisymmMonomial_eq_zero_of_not_strictMono {q N : ℕ} (hq : Odd q)
    {lam : OrdPartition N} (hnsm : ¬ StrictMono lam) :
    ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
      ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam j = 0 := by
  have hex : ∃ i j : Fin N, i < j ∧ lam i = lam j := by
    by_contra! h; apply hnsm; intro i j hij
    exact lt_of_le_of_ne (lam.monotone hij.le) (h i j hij)
  obtain ⟨i, j, hij, hlam⟩ := hex
  let τ : Equiv.Perm (Fin N) := Equiv.swap i j
  let S : MvPolynomial (Fin N) ℂ := ∑ σ : Equiv.Perm (Fin N),
    (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
      ∏ r : Fin N, (X (σ r) : MvPolynomial (Fin N) ℂ) ^ lam r
  have hneg : S = -S := by
    change S = - ∑ σ : Equiv.Perm (Fin N), _; rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
    have hsgn : Equiv.Perm.sign (σ * τ) = - Equiv.Perm.sign σ := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij.ne, mul_neg_one]
    have hpow : (((Equiv.Perm.sign (σ * τ) : ℤ) : ℂ) ^ q) =
        - (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) := by
      rw [hsgn, Units.val_neg, Int.cast_neg, Odd.neg_pow hq]
    have hlam_τ : ∀ r : Fin N, lam (τ r) = lam r := fun r ↦ by
      by_cases hri : r = i
      · subst hri; simp [τ, hlam]
      · by_cases hrj : r = j
        · subst hrj; simp [τ, hlam]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hri hrj]
    have hprod : (∏ r : Fin N, (X ((σ * τ) r) : MvPolynomial (Fin N) ℂ) ^ lam r) =
        ∏ r : Fin N, (X (σ r) : MvPolynomial (Fin N) ℂ) ^ lam r :=
      (Finset.prod_congr rfl fun r _ ↦ by rw [hlam_τ r]; rfl).trans
        (Equiv.prod_comp τ fun r ↦ (X (σ r) : MvPolynomial (Fin N) ℂ) ^ lam r)
    change (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) • _ =
      - ((((Equiv.Perm.sign (σ * τ) : ℤ) : ℂ) ^ q) •
        ∏ r : Fin N, (X ((σ * τ) r) : MvPolynomial (Fin N) ℂ) ^ lam r)
    rw [hpow, hprod, neg_smul, neg_neg]
  have h2 : (2 : ℂ) • S = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Fermion (`Odd q`) root-state expansion: the sum restricts to strictly increasing partitions
(`StrictMono λ`), for which `M(λ)! = 1`. -/
theorem monomialSymm_mul_vandermonde_eq_mps_fermion {q : ℕ} (hq : Odd q) (N : ℕ)
    (b : OrdPartition N) :
    monomialSymm N ℂ b *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin N) ℂ) - X j) ^ q) =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) •
        ∑ lam ∈ (Finset.univ : Finset { lam : OrdPartition N // lam ⪯ rootPart q N b }).filter
            (fun lam ↦ StrictMono lam.1),
          wCoeff q b lam.1 •
            ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
              ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam.1 j := by
  rw [monomialSymm_mul_vandermonde_eq_mps_partitions]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun lam : { lam : OrdPartition N // lam ⪯ rootPart q N b } ↦ StrictMono lam.1)]
  have hzero : ∑ lam ∈
      (Finset.univ : Finset { lam : OrdPartition N // lam ⪯ rootPart q N b }).filter
        (fun lam ↦ ¬ StrictMono lam.1),
      (wCoeff q b lam.1 / (lam.1.occFact : ℂ)) •
        ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) •
          ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ lam.1 j = 0 :=
    Finset.sum_eq_zero fun lam hlam ↦ by
      rw [antisymmMonomial_eq_zero_of_not_strictMono hq (Finset.mem_filter.mp hlam).2, smul_zero]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun lam hlam ↦ by
    simp [lam.1.occFact_eq_one_of_strictMono (Finset.mem_filter.mp hlam).2]

end RootStatesTheorem

section FactorizationTheorem

private lemma wListProd_append (q : ℕ) {M₁ M₂ : ℕ} (f : Fin M₁ → ℤ) (g : Fin M₂ → ℤ) :
    wListProd q (Fin.append f g) = wListProd q f * wListProd q g := by
  rw [wListProd_def, wListProd_def, wListProd_def, ← List.prod_append]; congr 1
  have hlen : (List.ofFn fun i : Fin M₁ ↦ WOp q (f i)).length = M₁ := List.length_ofFn
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_append]; split_ifs with h
  · rw [List.getElem_ofFn]; exact congrArg (WOp q) (Fin.append_left f g ⟨i, hlen ▸ h⟩)
  · have h' : M₁ ≤ i := hlen ▸ not_lt.mp h
    rw [List.getElem_ofFn]; simp only [hlen]
    rw [show (⟨i, by simpa using hi1⟩ : Fin (M₁ + M₂)) =
        Fin.natAdd M₁ ⟨i - M₁, by simp at hi1; omega⟩ from Fin.ext (by simp; omega),
      Fin.append_right]
private lemma wListProd_cast {q M₁ M₂ : ℕ} (hM : M₁ = M₂) (f : Fin M₁ → ℤ) :
    wListProd q f = wListProd q (fun i : Fin M₂ ↦ f (Fin.cast hM.symm i)) := by subst hM; rfl

/-- Exact operator-product factorization for `W(μ₁ ∪ μ₂, b_τ)` on `N₁ + N₂` particles. -/
theorem wProdWith_partConcat_factor (q : ℕ) {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁)
    (b₂ : OrdPartition N₂) (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h₁ : mu₁ ⪯ rootPart q N₁ b₁) (τ : Equiv.Perm (Fin (N₁ + N₂))) :
    wProdWith q (N₁ + N₂) (fun j ↦ (partConcat q b₁ mu₁ mu₂ h₁ j : ℤ))
        (fun j ↦ (bConcat b₁ b₂ (τ j) : ℤ)) =
      wProdWith q N₂ (fun j ↦ (mu₂ j : ℤ))
          (fun j ↦ (bConcat b₁ b₂ (τ (Fin.natAdd N₁ j)) : ℤ) - (b₁.lastVal : ℤ)) *
        wProdWith q N₁ (fun j ↦ (mu₁ j : ℤ))
          (fun j ↦ (bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) : ℤ)) := by
  rw [wProdWith_eq_wListProd, wProdWith_eq_wListProd, wProdWith_eq_wListProd,
    wListProd_cast (add_comm N₁ N₂), ← wListProd_append]
  congr 1; funext i; by_cases hi : i.1 < N₂
  · let j : Fin N₂ := ⟨i.1, hi⟩
    have hrev :
        (Fin.cast (add_comm N₁ N₂).symm (Fin.castAdd N₁ j)).rev = Fin.natAdd N₁ j.rev := by
      ext; simp [Fin.val_rev]; omega
    rw [show i = Fin.castAdd N₁ j from Fin.ext rfl, Fin.append_left, hrev,
      partConcat_apply_ge _ _ _ _ _ (Nat.le_add_right N₁ j.rev.1),
      congrArg mu₂ (Fin.ext (by simp) : (⟨(Fin.natAdd N₁ j.rev).1 - N₁, by
        rw [Fin.val_natAdd, Nat.add_sub_cancel_left]; exact j.rev.isLt⟩ : Fin N₂) = j.rev)]
    simp only [Fin.val_natAdd, Nat.cast_add, Nat.cast_mul]; ring
  · have hge : N₂ ≤ i.1 := not_lt.mp hi
    let j : Fin N₁ := ⟨i.1 - N₂, by omega⟩
    have hrev :
        (Fin.cast (add_comm N₁ N₂).symm (Fin.natAdd N₂ j)).rev = Fin.castAdd N₂ j.rev := by
      ext; simp [Fin.val_rev]; omega
    rw [show i = Fin.natAdd N₂ j from Fin.ext (by simp [j]; omega), Fin.append_right, hrev,
      partConcat_apply_lt _ _ _ _ _ j.rev.isLt]; rfl

private lemma finset_filter_lt_eq_image (N₁ N₂ : ℕ) :
    Finset.univ.filter (fun i : Fin (N₁ + N₂) ↦ i.1 < N₁) =
      Finset.univ.image (Fin.castAdd N₂) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
  exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
private lemma card_filter_lt (N₁ N₂ : ℕ) :
    (Finset.univ.filter (fun i : Fin (N₁ + N₂) ↦ i.1 < N₁)).card = N₁ := by
  rw [finset_filter_lt_eq_image, Finset.card_image_of_injective _ (Fin.castAdd_injective N₁ N₂),
    Finset.card_fin]
private lemma sum_filter_lt_bConcat {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (N₁ + N₂) ↦ i.1 < N₁), bConcat b₁ b₂ i =
      b₁.weight := by
  rw [finset_filter_lt_eq_image,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castAdd_injective N₁ N₂ h), OrdPartition.weight_def]
  exact Finset.sum_congr rfl fun j _ ↦ bConcat_apply_lt b₁ b₂ j.isLt

private lemma sum_bConcat_prefix_le {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    (τ : Equiv.Perm (Fin (N₁ + N₂))) :
    b₁.weight ≤ ∑ j : Fin N₁, bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) := by
  let b := bConcat b₁ b₂
  let L : Finset (Fin (N₁ + N₂)) := Finset.univ.filter fun i ↦ i.1 < N₁
  let S : Finset (Fin (N₁ + N₂)) := Finset.univ.image fun j : Fin N₁ ↦ τ (Fin.castAdd N₂ j)
  have hS : ∑ i ∈ S, b i = ∑ j : Fin N₁, b (τ (Fin.castAdd N₂ j)) :=
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castAdd_injective N₁ N₂ (τ.injective h)
  rw [← sum_filter_lt_bConcat b₁ b₂, ← hS]; change ∑ i ∈ L, b i ≤ ∑ i ∈ S, b i
  rw [← Finset.sdiff_union_inter L S, Finset.sum_union (Finset.disjoint_sdiff_inter L S)]
  conv_rhs => rw [← Finset.sdiff_union_inter S L,
    Finset.sum_union (Finset.disjoint_sdiff_inter S L), Finset.inter_comm S L]
  refine Nat.add_le_add_right ?_ _
  have hcards : (L \ S).card = (S \ L).card := by
    have h1 := Finset.card_sdiff_add_card_inter L S
    have h2 := Finset.card_sdiff_add_card_inter S L
    have hcardS : S.card = N₁ := by
      rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ Fin.castAdd_injective N₁ N₂ (τ.injective h)), Finset.card_fin]
    have hcardL : L.card = N₁ := card_filter_lt N₁ N₂
    rw [Finset.inter_comm] at h2; omega
  have h1 : ∑ i ∈ L \ S, b i ≤ (L \ S).card * b₁.lastVal :=
    (Finset.sum_le_sum fun i hi ↦ by
      have hiL := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      change b i ≤ b₁.lastVal; rw [bConcat_apply_lt b₁ b₂ hiL]
      exact b₁.le_lastVal ⟨i.1, hiL⟩).trans_eq (by simp)
  have h2 : (S \ L).card * b₁.lastVal ≤ ∑ i ∈ S \ L, b i :=
    (by simp : (S \ L).card * b₁.lastVal = ∑ _i ∈ S \ L, b₁.lastVal).trans_le
      (Finset.sum_le_sum fun i hi ↦ by
        have hiR : N₁ ≤ i.1 := not_lt.mp fun hlt ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        change b₁.lastVal ≤ b i; rw [bConcat_apply_ge b₁ b₂ hiR]; exact Nat.le_add_right _ _)
  rw [hcards] at h1; exact h1.trans h2

/-- Nullity criterion: `⟨0 | W(μ₁ ∪ μ₂, b_τ) | 0⟩ = 0` unless `∑_{j < N₁} b_{τ(j)} = |b₁|`. -/
theorem wProdWith_partConcat_inner_eq_zero (q : ℕ) {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁)
    (b₂ : OrdPartition N₂) (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h₁ : mu₁ ⪯ rootPart q N₁ b₁) (τ : Equiv.Perm (Fin (N₁ + N₂)))
    (hne : ∑ j : Fin N₁, bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) ≠ b₁.weight) :
    ⟪fockVac, toFock (wProdWith q (N₁ + N₂)
      (fun j ↦ (partConcat q b₁ mu₁ mu₂ h₁ j : ℤ))
      (fun j ↦ (bConcat b₁ b₂ (τ j) : ℤ)) coreVac)⟫_ℂ = 0 := by
  rw [wProdWith_partConcat_factor, mul_apply_eq_comp]
  set v₁ := wProdWith q N₁ (fun j ↦ (mu₁ j : ℤ))
    (fun j ↦ (bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) : ℤ)) coreVac
  have hmem : toFock v₁ ∈ momentumSubspaceInt
      ((b₁.weight : ℤ) - ∑ j : Fin N₁, (bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) : ℤ)) := by
    have hm := wProd_coreVac_mem_momentumSubspace q
      (fun j : Fin N₁ ↦ (mu₁ j : ℤ) - (bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) : ℤ))
    have hsum : ∑ j : Fin N₁, ((mu₁ j : ℤ) - (bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) : ℤ) -
        (q : ℤ) * j.1) =
        (b₁.weight : ℤ) - ∑ j : Fin N₁, (bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) : ℤ) := by
      have hmu_wt : ∑ j : Fin N₁, (mu₁ j : ℤ) =
          ∑ j : Fin N₁, ((q : ℤ) * j.1 + (b₁ j : ℤ)) := by
        exact_mod_cast (by simpa [OrdPartition.weight_def, rootPart_apply] using h₁.1)
      have hb1 : ∑ j : Fin N₁, (b₁ j : ℤ) = (b₁.weight : ℤ) := by simp [OrdPartition.weight_def]
      simp only [Finset.sum_sub_distrib, hmu_wt, Finset.sum_add_distrib, hb1]; ring
    rw [← wProdWith_def] at hm; rwa [hsum] at hm
  have hlt : b₁.weight < ∑ j : Fin N₁, bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) :=
    lt_of_le_of_ne (sum_bConcat_prefix_le b₁ b₂ τ) hne.symm
  have hneg : (b₁.weight : ℤ) - ∑ j : Fin N₁, (bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) : ℤ) < 0 := by
    have : (b₁.weight : ℤ) < ∑ j : Fin N₁, (bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) : ℤ) := by
      exact_mod_cast hlt
    omega
  rw [momentumSubspaceInt_of_neg hneg, Submodule.mem_bot] at hmem
  have hv₁ : v₁ = 0 := toFock.injective (hmem.trans (map_zero toFock).symm)
  rw [hv₁, map_zero, map_zero, inner_zero_right]

/-- Factorization when `τ` acts as block permutations `(τ₁, τ₂) ∈ S_{N₁} × S_{N₂}`. -/
theorem wProdWith_partConcat_inner_mul (q : ℕ) {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁)
    (b₂ : OrdPartition N₂) (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h₁ : mu₁ ⪯ rootPart q N₁ b₁) (τ : Equiv.Perm (Fin (N₁ + N₂)))
    (τ₁ : Equiv.Perm (Fin N₁)) (τ₂ : Equiv.Perm (Fin N₂))
    (hτ₁ : ∀ j : Fin N₁, τ (Fin.castAdd N₂ j) = Fin.castAdd N₂ (τ₁ j))
    (hτ₂ : ∀ j : Fin N₂, τ (Fin.natAdd N₁ j) = Fin.natAdd N₁ (τ₂ j)) :
    ⟪fockVac, toFock (wProdWith q (N₁ + N₂)
        (fun j ↦ (partConcat q b₁ mu₁ mu₂ h₁ j : ℤ))
        (fun j ↦ (bConcat b₁ b₂ (τ j) : ℤ)) coreVac)⟫_ℂ =
      ⟪fockVac, toFock (wProdWith q N₂ (fun j ↦ (mu₂ j : ℤ))
        (fun j ↦ (b₂ (τ₂ j) : ℤ)) coreVac)⟫_ℂ *
      ⟪fockVac, toFock (wProdWith q N₁ (fun j ↦ (mu₁ j : ℤ))
        (fun j ↦ (b₁ (τ₁ j) : ℤ)) coreVac)⟫_ℂ := by
  rw [wProdWith_partConcat_factor, mul_apply_eq_comp]
  have hb₁_eq : (fun j : Fin N₁ ↦ (bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) : ℤ)) =
      fun j : Fin N₁ ↦ (b₁ (τ₁ j) : ℤ) := funext fun j ↦ by
    rw [hτ₁ j, bConcat_apply_lt _ _ (τ₁ j).isLt]; rfl
  have hb₂_eq : (fun j : Fin N₂ ↦ (bConcat b₁ b₂ (τ (Fin.natAdd N₁ j)) : ℤ) - (b₁.lastVal : ℤ)) =
      fun j : Fin N₂ ↦ (b₂ (τ₂ j) : ℤ) := funext fun j ↦ by
    rw [hτ₂ j, bConcat_apply_ge _ _ (Nat.le_add_right N₁ (τ₂ j).1),
      congrArg b₂ (Fin.ext (by simp) :
        (⟨(Fin.natAdd N₁ (τ₂ j)).1 - N₁, by simp⟩ : Fin N₂) = τ₂ j)]
    push_cast; ring
  rw [hb₁_eq, hb₂_eq]
  have hsum_le : ∑ j : Fin N₁, ((mu₁ j : ℤ) - (b₁ (τ₁ j) : ℤ)) ≤
      (q : ℤ) * (N₁ * (N₁ - 1) / 2) := by
    have hmu_wt : ∑ j : Fin N₁, (mu₁ j : ℤ) =
        ∑ j : Fin N₁, ((q : ℤ) * j.1 + (b₁ j : ℤ)) := by
      exact_mod_cast (by simpa [OrdPartition.weight_def, rootPart_apply] using h₁.1)
    have hb_sum : ∑ j : Fin N₁, (b₁ (τ₁ j) : ℤ) = ∑ j : Fin N₁, (b₁ j : ℤ) :=
      Equiv.sum_comp τ₁ fun j ↦ (b₁ j : ℤ)
    rw [Finset.sum_sub_distrib, hmu_wt, Finset.sum_add_distrib, sum_mul_val_fin, hb_sum]; omega
  have hvec := wProd_coreVac_eq_inner_smul q (fun j ↦ (mu₁ j : ℤ) - (b₁ (τ₁ j) : ℤ)) hsum_le
  rw [← wProdWith_def] at hvec
  conv_lhs => rw [hvec]
  rw [map_smul, map_smul, inner_smul_right, mul_comm]

private lemma occ_bConcat_lt {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    {j : ℕ} (hj : j < b₁.lastVal) : (bConcat b₁ b₂).occ j = b₁.occ j := by
  simp only [ordPartition_occ_eq, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦
        have hlt : i.1 < N₁ := by
          by_contra hge; rw [bConcat_apply_ge _ _ (not_lt.mp hge)] at hi; omega
        ⟨⟨i.1, hlt⟩, by simpa [bConcat_apply_lt _ _ hlt] using hi⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨Fin.castAdd N₂ a, by rw [bConcat_apply_lt b₁ b₂ a.isLt]; exact ha⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl) }

private lemma occ_bConcat_gt {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    {j : ℕ} (hj : b₁.lastVal < j) : (bConcat b₁ b₂).occ j = b₂.occ (j - b₁.lastVal) := by
  simp only [ordPartition_occ_eq, ← Fintype.card_subtype]
  have hge_of : ∀ i : Fin (N₁ + N₂), bConcat b₁ b₂ i = j → N₁ ≤ i.1 := fun i hi ↦ by
    by_contra hlt; rw [bConcat_apply_lt _ _ (not_le.mp hlt)] at hi
    have := b₁.le_lastVal ⟨i.1, not_le.mp hlt⟩; omega
  exact Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦
        have hge := hge_of i hi
        ⟨⟨i.1 - N₁, by have := i.isLt; omega⟩, by rw [bConcat_apply_ge _ _ hge] at hi; omega⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨Fin.natAdd N₁ a, by
        rw [bConcat_apply_ge _ _ (Nat.le_add_right N₁ a.1),
          congrArg b₂ (Fin.ext (by simp) : (⟨(Fin.natAdd N₁ a).1 - N₁, by simp⟩ : Fin N₂) = a)]
        exact Nat.add_sub_of_le hj.le ▸ congrArg (b₁.lastVal + ·) ha⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by have := hge_of i hi; dsimp; omega))
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext (by simp)) }

private lemma occFact_bConcat_eq {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) :
    (bConcat b₁ b₂).occFact *
        (Nat.factorial (b₁.occ b₁.lastVal) * Nat.factorial (b₂.occ 0)) =
      Nat.factorial ((bConcat b₁ b₂).occ b₁.lastVal) * (b₁.occFact * b₂.occFact) := by
  let v := b₁.lastVal; let M₂ := b₂.lastVal
  have hb_le : ∀ i : Fin (N₁ + N₂), bConcat b₁ b₂ i ≤ v + M₂ := fun i ↦ by
    by_cases hi : i.1 < N₁
    · rw [bConcat_apply_lt _ _ hi]; exact (b₁.le_lastVal _).trans (Nat.le_add_right _ _)
    · rw [bConcat_apply_ge _ _ (not_lt.mp hi)]; exact Nat.add_le_add_left (b₂.le_lastVal _) _
  rw [(bConcat b₁ b₂).occFact_eq_prod_of_le hb_le, b₁.occFact_eq_prod_of_le b₁.le_lastVal,
    b₂.occFact_eq_prod_of_le b₂.le_lastVal]
  have hr1 : Finset.range (v + M₂ + 1) =
      Finset.range (v + 1) ∪ (Finset.Icc 1 M₂).image (v + ·) := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun hj ↦ if hjv : j ≤ v then Or.inl (by omega)
        else Or.inr ⟨j - v, ⟨by omega, by omega⟩, by omega⟩,
      fun h ↦ by rcases h with h | ⟨k, ⟨_, hk2⟩, rfl⟩ <;> omega⟩
  have hdisj : Disjoint (Finset.range (v + 1)) ((Finset.Icc 1 M₂).image (v + ·)) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at h1 h2; omega
  have hsplit_b : ∏ j ∈ Finset.range (v + M₂ + 1), Nat.factorial ((bConcat b₁ b₂).occ j) =
      (∏ j ∈ Finset.range v, Nat.factorial (b₁.occ j)) *
        Nat.factorial ((bConcat b₁ b₂).occ v) *
        ∏ k ∈ Finset.Icc 1 M₂, Nat.factorial (b₂.occ k) := by
    rw [hr1, Finset.prod_union hdisj, Finset.prod_range_succ,
      Finset.prod_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
    congr 1
    · congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
        rw [occ_bConcat_lt b₁ b₂ (Finset.mem_range.mp hj)]
    · exact Finset.prod_congr rfl fun k hk ↦ by
        have := (Finset.mem_Icc.mp hk).1
        rw [occ_bConcat_gt b₁ b₂ (by omega : v < v + k), Nat.add_sub_cancel_left]
  have hsplit_b2 : ∏ j ∈ Finset.range (M₂ + 1), Nat.factorial (b₂.occ j) =
      Nat.factorial (b₂.occ 0) * ∏ k ∈ Finset.Icc 1 M₂, Nat.factorial (b₂.occ k) := by
    rw [Finset.prod_range_succ']
    have heq : Finset.Icc 1 M₂ = (Finset.range M₂).image (· + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ by omega⟩
    rw [heq, Finset.prod_image (fun _ _ _ _ h ↦ by omega), mul_comm]
  rw [hsplit_b, Finset.prod_range_succ, hsplit_b2]; ring

private lemma blockPerm_apply_castAdd {N₁ N₂ : ℕ} (τ₁ : Equiv.Perm (Fin N₁))
    (τ₂ : Equiv.Perm (Fin N₂)) (j : Fin N₁) :
    finSumFinEquiv.permCongr (Equiv.sumCongr τ₁ τ₂) (Fin.castAdd N₂ j) =
      Fin.castAdd N₂ (τ₁ j) := by
  change finSumFinEquiv ((Equiv.sumCongr τ₁ τ₂) (finSumFinEquiv.symm (Fin.castAdd N₂ j))) = _
  rw [← finSumFinEquiv_apply_left j, finSumFinEquiv.symm_apply_apply]
  simp [finSumFinEquiv_apply_left]

private lemma blockPerm_apply_natAdd {N₁ N₂ : ℕ} (τ₁ : Equiv.Perm (Fin N₁))
    (τ₂ : Equiv.Perm (Fin N₂)) (j : Fin N₂) :
    finSumFinEquiv.permCongr (Equiv.sumCongr τ₁ τ₂) (Fin.natAdd N₁ j) =
      Fin.natAdd N₁ (τ₂ j) := by
  change finSumFinEquiv ((Equiv.sumCongr τ₁ τ₂) (finSumFinEquiv.symm (Fin.natAdd N₁ j))) = _
  rw [← finSumFinEquiv_apply_right j, finSumFinEquiv.symm_apply_apply]
  simp [finSumFinEquiv_apply_right]

private lemma blockPerm_image_lt {N₁ N₂ : ℕ} (τ₀ : Equiv.Perm (Fin (N₁ + N₂)))
    (hτ₀ : ∀ j : Fin N₁, (τ₀ (Fin.castAdd N₂ j)).1 < N₁) :
    (Finset.univ.filter fun i : Fin (N₁ + N₂) ↦ i.1 < N₁).image τ₀ =
      Finset.univ.filter fun i : Fin (N₁ + N₂) ↦ i.1 < N₁ :=
  Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hi' := (Finset.mem_filter.mp hi).2
      have : i = Fin.castAdd N₂ ⟨i.1, hi'⟩ := Fin.ext rfl
      rw [this]; exact hτ₀ ⟨i.1, hi'⟩⟩) (by rw [Finset.card_image_of_injective _ τ₀.injective])

private lemma sum_blockPerm_eq_prod {N₁ N₂ : ℕ} (f : Equiv.Perm (Fin (N₁ + N₂)) → ℂ)
    (f₁ : Equiv.Perm (Fin N₁) → ℂ) (f₂ : Equiv.Perm (Fin N₂) → ℂ)
    (hfac : ∀ τ₁ τ₂, f (finSumFinEquiv.permCongr (Equiv.sumCongr τ₁ τ₂)) = f₂ τ₂ * f₁ τ₁) :
    ∑ τ₀ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (N₁ + N₂)) ↦
        ∀ j : Fin N₁, (τ (Fin.castAdd N₂ j)).1 < N₁), f τ₀ =
      (∑ τ₂ : Equiv.Perm (Fin N₂), f₂ τ₂) * ∑ τ₁ : Equiv.Perm (Fin N₁), f₁ τ₁ := by
  let bm (p : Equiv.Perm (Fin N₁) × Equiv.Perm (Fin N₂)) :=
    finSumFinEquiv.permCongr (Equiv.sumCongr p.1 p.2)
  have hbij : ∑ τ₀ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (N₁ + N₂)) ↦
        ∀ j : Fin N₁, (τ (Fin.castAdd N₂ j)).1 < N₁), f τ₀ =
      ∑ p : Equiv.Perm (Fin N₁) × Equiv.Perm (Fin N₂), f (bm p) := by
    symm; refine Finset.sum_bij (fun p _ ↦ bm p)
      (fun ⟨τ₁, τ₂⟩ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
        rw [blockPerm_apply_castAdd]; exact (τ₁ j).isLt⟩)
      (fun ⟨τ₁, τ₂⟩ _ ⟨τ₁', τ₂'⟩ _ h ↦ Prod.ext
        (Equiv.ext fun j ↦ Fin.castAdd_injective N₁ N₂ (by
          have h0 := congrArg (· (Fin.castAdd N₂ j)) h
          rwa [blockPerm_apply_castAdd, blockPerm_apply_castAdd] at h0))
        (Equiv.ext fun j ↦ Fin.natAdd_injective N₂ N₁ (by
          have h0 := congrArg (· (Fin.natAdd N₁ j)) h
          rwa [blockPerm_apply_natAdd, blockPerm_apply_natAdd] at h0)))
      (fun τ₀ hτ₀ ↦ ?_) (fun _ _ ↦ rfl)
    have hτ₀' := (Finset.mem_filter.mp hτ₀).2
    have hge (j : Fin N₂) : N₁ ≤ (τ₀ (Fin.natAdd N₁ j)).1 := by
      by_contra! hlt
      have hm : τ₀ (Fin.natAdd N₁ j) ∈
          (Finset.univ.filter fun i : Fin (N₁ + N₂) ↦ i.1 < N₁).image τ₀ := by
        rw [blockPerm_image_lt τ₀ hτ₀']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      obtain ⟨i, hiL, hi⟩ := Finset.mem_image.mp hm
      have h1 := congrArg Fin.val (τ₀.injective hi); have h2 := (Finset.mem_filter.mp hiL).2
      simp only [Fin.val_natAdd] at h1; omega
    let f₁' : Fin N₁ → Fin N₁ := fun j ↦ ⟨(τ₀ (Fin.castAdd N₂ j)).1, hτ₀' j⟩
    let f₂' : Fin N₂ → Fin N₂ := fun j ↦ ⟨(τ₀ (Fin.natAdd N₁ j)).1 - N₁, by
      have := (τ₀ (Fin.natAdd N₁ j)).isLt; have := hge j; omega⟩
    have hf₁ : Function.Bijective f₁' := (Finite.injective_iff_bijective).mp fun a b hab ↦
      Fin.castAdd_injective N₁ N₂ (τ₀.injective (Fin.ext (by
        simpa [f₁'] using congrArg Fin.val hab)))
    have hf₂ : Function.Bijective f₂' := (Finite.injective_iff_bijective).mp fun a b hab ↦
      Fin.natAdd_injective N₂ N₁ (τ₀.injective (Fin.ext (by
        have ha := hge a; have hb := hge b
        have hv : (f₂' a).1 = (f₂' b).1 := congrArg Fin.val hab; dsimp [f₂'] at hv; omega)))
    refine ⟨(Equiv.ofBijective f₁' hf₁, Equiv.ofBijective f₂' hf₂), Finset.mem_univ _,
      Equiv.ext fun i ↦ ?_⟩
    by_cases hi : i.1 < N₁
    · have : i = Fin.castAdd N₂ ⟨i.1, hi⟩ := Fin.ext rfl
      rw [this, blockPerm_apply_castAdd]; exact Fin.ext rfl
    · have : i = Fin.natAdd N₁ ⟨i.1 - N₁, by omega⟩ := Fin.ext (by simp; omega)
      rw [this, blockPerm_apply_natAdd]; have hj := hge ⟨i.1 - N₁, by omega⟩
      exact Fin.ext (by simp only [Fin.val_natAdd, Equiv.ofBijective_apply, f₂']; omega)
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [show ∀ x y, f (bm (x, y)) = f₂ y * f₁ x from hfac]
  rw [Finset.sum_comm, ← Finset.sum_mul_sum]

private lemma exists_blockPerm_of_good {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    (τ : Equiv.Perm (Fin (N₁ + N₂)))
    (hsum_eq : ∑ j : Fin N₁, bConcat b₁ b₂ (τ (Fin.castAdd N₂ j)) = b₁.weight) :
    ∃ (τ₀ : Equiv.Perm (Fin (N₁ + N₂)))
      (u : Equiv.Perm (Subtype fun i : Fin (N₁ + N₂) ↦ bConcat b₁ b₂ i = b₁.lastVal)),
      (∀ j : Fin N₁, (τ₀ (Fin.castAdd N₂ j)).1 < N₁) ∧ u.ofSubtype * τ₀ = τ := by
  let b := bConcat b₁ b₂; let v := b₁.lastVal
  let L : Finset (Fin (N₁ + N₂)) := Finset.univ.filter fun i ↦ i.1 < N₁
  let S : Finset (Fin (N₁ + N₂)) := Finset.univ.image fun j : Fin N₁ ↦ τ (Fin.castAdd N₂ j)
  have hS_wt : ∑ s ∈ S, b s = b₁.weight :=
    (Finset.sum_image fun _ _ _ _ h ↦ Fin.castAdd_injective N₁ N₂ (τ.injective h)).trans hsum_eq
  have hLS : ∑ s ∈ S \ L, b s = ∑ i ∈ L \ S, b i := by
    have hs := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := L)) (f := b.toFun)
    have hl := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := L)) (f := b.toFun)
    have hL_wt : ∑ i ∈ L, b i = b₁.weight := sum_filter_lt_bConcat b₁ b₂
    rw [show S \ (S ∩ L) = S \ L by ext x; simp] at hs
    rw [show L \ (S ∩ L) = L \ S by ext x; simp] at hl
    change ∑ x ∈ S \ L, b x + ∑ x ∈ S ∩ L, b x = ∑ x ∈ S, b x at hs
    change ∑ x ∈ L \ S, b x + ∑ x ∈ S ∩ L, b x = ∑ x ∈ L, b x at hl; omega
  have hcards : (L \ S).card = (S \ L).card := by
    have h1 := Finset.card_sdiff_add_card_inter L S
    have h2 := Finset.card_sdiff_add_card_inter S L
    have hcardS : S.card = N₁ := by
      rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ Fin.castAdd_injective N₁ N₂ (τ.injective h)), Finset.card_fin]
    have hcardL : L.card = N₁ := card_filter_lt N₁ N₂
    rw [Finset.inter_comm] at h2; omega
  have hle_L : ∀ i ∈ L \ S, b i ≤ v := fun i hi ↦ by
    have hiL := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    change b i ≤ v; rw [bConcat_apply_lt b₁ b₂ hiL]; exact b₁.le_lastVal ⟨i.1, hiL⟩
  have hge_S : ∀ s ∈ S \ L, v ≤ b s := fun s hs ↦ by
    have hsR : N₁ ≤ s.1 := not_lt.mp fun hlt ↦
      (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    change v ≤ b s; rw [bConcat_apply_ge b₁ b₂ hsR]; exact Nat.le_add_right _ _
  have hsum_eq_v : ∑ s ∈ S \ L, b s = (S \ L).card * v := by
    have h1 := (by simp : (S \ L).card * v = ∑ _s ∈ S \ L, v).trans_le (Finset.sum_le_sum hge_S)
    have h2 := (Finset.sum_le_sum hle_L).trans_eq (by simp : ∑ _i ∈ L \ S, v = (L \ S).card * v)
    rw [hcards] at h2; omega
  have hS_v : ∀ s ∈ S \ L, b s = v := fun s hs ↦ by
    by_contra hne
    have hgt : (S \ L).card * v < ∑ r ∈ S \ L, b r :=
      (by simp : (S \ L).card * v = ∑ _r ∈ S \ L, v).trans_lt
        (Finset.sum_lt_sum hge_S ⟨s, hs, lt_of_le_of_ne (hge_S s hs) (Ne.symm hne)⟩)
    omega
  have hL_v : ∀ i ∈ L \ S, b i = v := fun i hi ↦ by
    by_contra hne
    have hlt_sum : ∑ r ∈ L \ S, b r < (L \ S).card * v :=
      (Finset.sum_lt_sum hle_L ⟨i, hi, lt_of_le_of_ne (hle_L i hi) hne⟩).trans_eq (by simp)
    rw [hcards] at hlt_sum; omega
  let eqv : { s : Fin (N₁ + N₂) // s ∈ S \ L } ≃ { i : Fin (N₁ + N₂) // i ∈ L \ S } :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcards.symm)
  let wFun : Subtype (fun i : Fin (N₁ + N₂) ↦ b i = v) →
      Subtype (fun i : Fin (N₁ + N₂) ↦ b i = v) := fun x ↦
    if hx1 : x.1 ∈ S \ L then ⟨(eqv ⟨x.1, hx1⟩).1, hL_v _ (eqv ⟨x.1, hx1⟩).2⟩
    else if hx2 : x.1 ∈ L \ S then ⟨(eqv.symm ⟨x.1, hx2⟩).1, hS_v _ (eqv.symm ⟨x.1, hx2⟩).2⟩
    else x
  have hw_inv : Function.Involutive wFun := fun x ↦ by
    dsimp [wFun]; by_cases h1 : x.1 ∈ S \ L
    · have hnot : (eqv ⟨x.1, h1⟩).1 ∉ S \ L := fun hc ↦
        (Finset.mem_sdiff.mp (eqv ⟨x.1, h1⟩).2).2 (Finset.mem_sdiff.mp hc).1
      simp only [h1, hnot, (eqv ⟨x.1, h1⟩).2, ↓reduceDIte]; exact Subtype.ext (by simp)
    · by_cases h2 : x.1 ∈ L \ S
      · simp only [h1, h2, (eqv.symm ⟨x.1, h2⟩).2, ↓reduceDIte]; exact Subtype.ext (by simp)
      · simp only [h1, h2, ↓reduceDIte]
  let w := hw_inv.toPerm wFun
  refine ⟨w.ofSubtype * τ, w⁻¹, fun j ↦ ?_, by rw [map_inv, ← mul_assoc, inv_mul_cancel, one_mul]⟩
  change (w.ofSubtype (τ (Fin.castAdd N₂ j))).1 < N₁
  have hmemS : τ (Fin.castAdd N₂ j) ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  by_cases hLmem : τ (Fin.castAdd N₂ j) ∈ L
  · have hnot1 : τ (Fin.castAdd N₂ j) ∉ S \ L := fun h ↦ (Finset.mem_sdiff.mp h).2 hLmem
    have hnot2 : τ (Fin.castAdd N₂ j) ∉ L \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hmemS
    by_cases hp : b (τ (Fin.castAdd N₂ j)) = v
    · rw [Equiv.Perm.ofSubtype_apply_of_mem w hp]
      change (wFun ⟨τ (Fin.castAdd N₂ j), hp⟩).1.1 < N₁
      simp only [wFun, hnot1, hnot2, ↓reduceDIte]; exact (Finset.mem_filter.mp hLmem).2
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem w hp]; exact (Finset.mem_filter.mp hLmem).2
  · have hSL : τ (Fin.castAdd N₂ j) ∈ S \ L := Finset.mem_sdiff.mpr ⟨hmemS, hLmem⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem w (hS_v _ hSL)]
    change (wFun ⟨τ (Fin.castAdd N₂ j), hS_v _ hSL⟩).1.1 < N₁
    simp only [wFun, hSL, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (eqv ⟨_, hSL⟩).2).1).2

private lemma card_fiber_blockPerm_eq {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    (τ₀ : Equiv.Perm (Fin (N₁ + N₂)))
    (u₀ : Equiv.Perm (Subtype fun i : Fin (N₁ + N₂) ↦ bConcat b₁ b₂ i = b₁.lastVal))
    (hτ₀ : ∀ j : Fin N₁, (τ₀ (Fin.castAdd N₂ j)).1 < N₁) :
    (((Finset.univ.filter (fun τ : Equiv.Perm (Fin (N₁ + N₂)) ↦
        ∀ j : Fin N₁, (τ (Fin.castAdd N₂ j)).1 < N₁)) ×ˢ
        (Finset.univ : Finset (Equiv.Perm (Subtype fun i : Fin (N₁ + N₂) ↦
          bConcat b₁ b₂ i = b₁.lastVal)))).filter
      fun q' ↦ q'.2.ofSubtype * q'.1 = u₀.ofSubtype * τ₀).card =
      Nat.factorial (b₁.occ b₁.lastVal) * Nat.factorial (b₂.occ 0) := by
  let N := N₁ + N₂; let b := bConcat b₁ b₂; let v := b₁.lastVal
  let p : Fin N → Prop := fun i ↦ b i = v; let H := Equiv.Perm (Subtype p)
  let BlockPerm := Finset.univ.filter fun τ : Equiv.Perm (Fin N) ↦
    ∀ j : Fin N₁, (τ (Fin.castAdd N₂ j)).1 < N₁
  let Lp := { x : Subtype p // x.1.1 < N₁ }; let Rp := { x : Subtype p // N₁ ≤ x.1.1 }
  let K := { g : H // ∀ x : Subtype p, x.1.1 < N₁ → (g x).1.1 < N₁ }
  let e₂ : { q' : Equiv.Perm (Fin N) × H // q'.1 ∈ BlockPerm ∧ q'.2.ofSubtype * q'.1 =
      u₀.ofSubtype * τ₀ } ≃ K :=
    { toFun := fun ⟨⟨τ₀', u'⟩, hbp', heq⟩ ↦ ⟨u'⁻¹ * u₀, fun x hx ↦ by
        have hm : x.1 ∈ (Finset.univ.filter fun i : Fin N ↦ i.1 < N₁).image τ₀ := by
          rw [blockPerm_image_lt τ₀ hτ₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        obtain ⟨i, hiL, hi⟩ := Finset.mem_image.mp hm
        have hi' := (Finset.mem_filter.mp hiL).2
        have hτ0 : τ₀ (Fin.castAdd N₂ ⟨i.1, hi'⟩) = x.1 := by
          rw [show (Fin.castAdd N₂ ⟨i.1, hi'⟩ : Fin N) = i from Fin.ext rfl, hi]
        have hg : (u'⁻¹ * u₀).ofSubtype * τ₀ = τ₀' := by
          rw [map_mul, map_inv, mul_assoc, ← heq, ← mul_assoc, inv_mul_cancel, one_mul]
        have hval : ((u'⁻¹ * u₀) x).1 = τ₀' (Fin.castAdd N₂ ⟨i.1, hi'⟩) := by
          rw [← Equiv.Perm.ofSubtype_apply_of_mem (u'⁻¹ * u₀) x.2, ← hτ0]
          exact DFunLike.congr_fun hg (Fin.castAdd N₂ ⟨i.1, hi'⟩)
        rw [hval]; exact (Finset.mem_filter.mp hbp').2 ⟨i.1, hi'⟩⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨⟨g.ofSubtype * τ₀, u₀ * g⁻¹⟩,
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
          change (g.ofSubtype (τ₀ (Fin.castAdd N₂ j))).1 < N₁
          by_cases hp : p (τ₀ (Fin.castAdd N₂ j))
          · rw [Equiv.Perm.ofSubtype_apply_of_mem g hp]; exact hg _ (hτ₀ j)
          · rw [Equiv.Perm.ofSubtype_apply_of_not_mem g hp]; exact hτ₀ j⟩,
         by rw [map_mul, map_inv, mul_assoc, ← mul_assoc (g.ofSubtype)⁻¹ g.ofSubtype,
             inv_mul_cancel, one_mul]⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _, heq⟩ ↦ Subtype.ext (Prod.ext
        (by dsimp; rw [map_mul, map_inv, mul_assoc, ← heq, ← mul_assoc, inv_mul_cancel, one_mul])
        (by dsimp; group))
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by dsimp; group) }
  let glue (g₁ : Equiv.Perm Lp) (g₂ : Equiv.Perm Rp) : H :=
    { toFun := fun x ↦ if hx : x.1.1 < N₁ then (g₁ ⟨x, hx⟩).1 else (g₂ ⟨x, not_lt.mp hx⟩).1
      invFun := fun x ↦
        if hx : x.1.1 < N₁ then (g₁.symm ⟨x, hx⟩).1 else (g₂.symm ⟨x, not_lt.mp hx⟩).1
      left_inv := fun x ↦ by
        dsimp; by_cases h1 : x.1.1 < N₁
        · simp only [h1, (g₁ ⟨x, h1⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val (g₁.left_inv ⟨x, h1⟩)
        · simp only [h1, not_lt.mpr (g₂ ⟨x, not_lt.mp h1⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val (g₂.left_inv ⟨x, not_lt.mp h1⟩)
      right_inv := fun x ↦ by
        dsimp; by_cases h1 : x.1.1 < N₁
        · simp only [h1, (g₁.symm ⟨x, h1⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val (g₁.right_inv ⟨x, h1⟩)
        · simp only [h1, not_lt.mpr (g₂.symm ⟨x, not_lt.mp h1⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val (g₂.right_inv ⟨x, not_lt.mp h1⟩) }
  let e₁ : K ≃ Equiv.Perm Lp × Equiv.Perm Rp :=
    { toFun := fun ⟨g, hg⟩ ↦
        let f₁ : Lp → Lp := fun x ↦ ⟨g x.1, hg x.1 x.2⟩
        let g₁ := Equiv.ofBijective f₁ ((Finite.injective_iff_bijective).mp fun _ _ hab ↦
          Subtype.ext (g.injective (congrArg Subtype.val hab)))
        have hgr : ∀ x : Rp, N₁ ≤ (g x.1).1.1 := fun x ↦ by
          by_contra! hlt; obtain ⟨y, hy⟩ := g₁.surjective ⟨g x.1, hlt⟩
          have hyx : y.1 = x.1 := g.injective (congrArg Subtype.val hy)
          have h1 := y.2; have h2 := x.2; rw [hyx] at h1; omega
        (g₁, Equiv.ofBijective (fun x : Rp ↦ (⟨g x.1, hgr x⟩ : Rp))
          ((Finite.injective_iff_bijective).mp fun _ _ hab ↦
            Subtype.ext (g.injective (congrArg Subtype.val hab))))
      invFun := fun ⟨g₁, g₂⟩ ↦ ⟨glue g₁ g₂, fun x hx ↦ by
        change (if h : x.1.1 < N₁ then (g₁ ⟨x, h⟩).1 else (g₂ ⟨x, not_lt.mp h⟩).1).1.1 < N₁
        split_ifs; exact (g₁ ⟨x, hx⟩).2⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by
        change (if x.1.1 < N₁ then g x else g x) = g x; simp)
      right_inv := fun ⟨g₁, g₂⟩ ↦ Prod.ext
        (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (by
          change (if h : x.1.1 < N₁ then (g₁ ⟨x, h⟩).1 else (g₂ ⟨x, not_lt.mp h⟩).1) = _
          split_ifs; rfl))
        (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (by
          change (if h : x.1.1 < N₁ then (g₁ ⟨x, h⟩).1 else (g₂ ⟨x, not_lt.mp h⟩).1) = _
          split_ifs with h; · exact absurd h (not_lt.mpr hx)
          · rfl)) }
  have hcard_L : Fintype.card Lp = b₁.occ v := by
    rw [ordPartition_occ_eq, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨⟨x.1.1.1, x.2⟩, by
          have hx := x.1.2; dsimp [p, b] at hx; rwa [bConcat_apply_lt b₁ b₂ x.2] at hx⟩
        invFun := fun a ↦ ⟨⟨Fin.castAdd N₂ a.1, by simp [p, b, bConcat_apply_lt, a.2]⟩, a.1.isLt⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard_R : Fintype.card Rp = b₂.occ 0 := by
    rw [ordPartition_occ_eq, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨⟨x.1.1.1 - N₁, by have := x.1.1.isLt; omega⟩, by
          have hx := x.1.2; dsimp [p, b] at hx; rw [bConcat_apply_ge b₁ b₂ x.2] at hx; omega⟩
        invFun := fun a ↦ ⟨⟨Fin.natAdd N₁ a.1, by
          change bConcat b₁ b₂ (Fin.natAdd N₁ a.1) = v
          rw [bConcat_apply_ge b₁ b₂ (Nat.le_add_right N₁ a.1.1),
            congrArg b₂ (Fin.ext (by simp) :
              (⟨(Fin.natAdd N₁ a.1).1 - N₁, by simp⟩ : Fin N₂) = a.1),
            a.2, add_zero]⟩, Nat.le_add_right N₁ a.1.1⟩
        left_inv := fun ⟨⟨_, _⟩, hge⟩ ↦ Subtype.ext (Subtype.ext (Fin.ext (by
          dsimp; dsimp at hge; omega)))
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext (by simp)) }
  rw [← Fintype.card_coe]
  have hfilt : ((BlockPerm ×ˢ (Finset.univ : Finset H)).filter
      fun q' ↦ q'.2.ofSubtype * q'.1 = u₀.ofSubtype * τ₀) ≃
      { q' : Equiv.Perm (Fin N) × H // q'.1 ∈ BlockPerm ∧ q'.2.ofSubtype * q'.1 =
        u₀.ofSubtype * τ₀ } :=
    { toFun := fun ⟨q', hq'⟩ ↦ ⟨q', by simpa only [Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true] using hq'⟩
      invFun := fun ⟨q', hq'⟩ ↦ ⟨q', Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hq'.1, Finset.mem_univ _⟩, hq'.2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr (hfilt.trans (e₂.trans e₁)), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, hcard_L, hcard_R]

/-- Multiplicative factorization of `wCoeff` under concatenation:
`w_{b₁, b₂}(μ₁ ∪ μ₂) = w_{b₂}(μ₂) * w_{b₁}(μ₁)`. -/
theorem wCoeff_partConcat (q : ℕ) {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂) (h₁ : mu₁ ⪯ rootPart q N₁ b₁) :
    wCoeff q (bConcat b₁ b₂) (partConcat q b₁ mu₁ mu₂ h₁) =
      wCoeff q b₂ mu₂ * wCoeff q b₁ mu₁ := by
  let N := N₁ + N₂; let b := bConcat b₁ b₂; let mu := partConcat q b₁ mu₁ mu₂ h₁
  let v := b₁.lastVal
  let f : Equiv.Perm (Fin N) → ℂ := fun τ ↦
    ⟪fockVac, toFock (wProdWith q N (fun j ↦ (mu j : ℤ)) (fun j ↦ (b (τ j) : ℤ)) coreVac)⟫_ℂ
  let f₁ : Equiv.Perm (Fin N₁) → ℂ := fun τ₁ ↦
    ⟪fockVac, toFock (wProdWith q N₁ (fun j ↦ (mu₁ j : ℤ)) (fun j ↦ (b₁ (τ₁ j) : ℤ)) coreVac)⟫_ℂ
  let f₂ : Equiv.Perm (Fin N₂) → ℂ := fun τ₂ ↦
    ⟪fockVac, toFock (wProdWith q N₂ (fun j ↦ (mu₂ j : ℤ)) (fun j ↦ (b₂ (τ₂ j) : ℤ)) coreVac)⟫_ℂ
  let Good : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun τ ↦ ∑ j : Fin N₁, b (τ (Fin.castAdd N₂ j)) = b₁.weight
  let BlockPerm : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun τ ↦ ∀ j : Fin N₁, (τ (Fin.castAdd N₂ j)).1 < N₁
  let H := Equiv.Perm (Subtype fun i : Fin N ↦ b i = v)
  have hf_zero : ∑ τ : Equiv.Perm (Fin N), f τ = ∑ τ ∈ Good, f τ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ ↦ ∑ j : Fin N₁, b (τ (Fin.castAdd N₂ j)) = b₁.weight) f,
      Finset.sum_eq_zero fun τ hτ ↦
        wProdWith_partConcat_inner_eq_zero q b₁ b₂ mu₁ mu₂ h₁ τ (Finset.mem_filter.mp hτ).2,
      add_zero]
  have hbp_comp (u : H) : b.toFun ∘ u.ofSubtype = b.toFun := funext fun i ↦ by
    change b (u.ofSubtype i) = b i
    by_cases hi : b i = v
    · rw [Equiv.Perm.ofSubtype_apply_of_mem u hi]; exact (u ⟨i, hi⟩).2.trans hi.symm
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem u hi]
  have hf_inv (u : H) (τ : Equiv.Perm (Fin N)) : f (u.ofSubtype * τ) = f τ := by
    simp only [f, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [show (fun j : Fin N ↦ (b (u.ofSubtype (τ j)) : ℤ)) = fun j ↦ (b (τ j) : ℤ) from
      funext fun j ↦ congrArg Int.ofNat (congrFun (hbp_comp u) (τ j))]
  have hmaps : ∀ q' ∈ BlockPerm ×ˢ (Finset.univ : Finset H), q'.2.ofSubtype * q'.1 ∈ Good :=
    fun ⟨τ₀, u⟩ hq' ↦ by
      have hτ₀ := (Finset.mem_filter.mp (Finset.mem_product.mp hq').1).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have heq : ∑ j : Fin N₁, b ((u.ofSubtype * τ₀) (Fin.castAdd N₂ j)) =
          ∑ j : Fin N₁, b (τ₀ (Fin.castAdd N₂ j)) :=
        Finset.sum_congr rfl fun j _ ↦ congrFun (hbp_comp u) _
      have hL : Finset.univ.image (fun j : Fin N₁ ↦ τ₀ (Fin.castAdd N₂ j)) =
          Finset.univ.filter fun i : Fin N ↦ i.1 < N₁ := by
        refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j _ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₀ j⟩) ?_
        rw [Finset.card_image_of_injective _
            (fun _ _ h ↦ Fin.castAdd_injective N₁ N₂ (τ₀.injective h)),
          Finset.card_fin, card_filter_lt]
      rw [heq, ← Finset.sum_image (fun _ _ _ _ h ↦ Fin.castAdd_injective N₁ N₂ (τ₀.injective h)),
        hL]
      exact sum_filter_lt_bConcat b₁ b₂
  have hsum_prod1 : ∑ q' ∈ BlockPerm ×ˢ (Finset.univ : Finset H), f (q'.2.ofSubtype * q'.1) =
      (Nat.factorial (b.occ v) : ℂ) * ∑ τ₀ ∈ BlockPerm, f τ₀ := by
    rw [Finset.sum_product_right]; simp_rw [hf_inv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_subtype,
      ← ordPartition_occ_eq, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, mul_comm]
  have hsum_prod2 : ∑ q' ∈ BlockPerm ×ˢ (Finset.univ : Finset H), f (q'.2.ofSubtype * q'.1) =
      (Nat.factorial (b₁.occ v) * Nat.factorial (b₂.occ 0) : ℂ) * ∑ τ ∈ Good, f τ := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    obtain ⟨τ₀, u₀, hτ₀_bp, hτ_eq⟩ :=
      exists_blockPerm_of_good b₁ b₂ τ (Finset.mem_filter.mp hτ).2
    rw [Finset.sum_congr rfl fun q' hq' ↦ by rw [(Finset.mem_filter.mp hq').2],
      Finset.sum_const, ← hτ_eq, card_fiber_blockPerm_eq b₁ b₂ τ₀ u₀ hτ₀_bp,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
    push_cast; ring
  have hblock : ∑ τ₀ ∈ BlockPerm, f τ₀ = (∑ τ₂, f₂ τ₂) * ∑ τ₁, f₁ τ₁ :=
    sum_blockPerm_eq_prod f f₁ f₂ fun τ₁ τ₂ ↦ wProdWith_partConcat_inner_mul q b₁ b₂ mu₁ mu₂ h₁ _
      τ₁ τ₂ (blockPerm_apply_castAdd τ₁ τ₂) (blockPerm_apply_natAdd τ₁ τ₂)
  rw [wCoeff_def, wCoeff_def, wCoeff_def]
  change (1 / (b.occFact : ℂ)) * ∑ τ, f τ =
    ((1 / (b₂.occFact : ℂ)) * ∑ τ₂, f₂ τ₂) * ((1 / (b₁.occFact : ℂ)) * ∑ τ₁, f₁ τ₁)
  rw [hf_zero]
  have hocc1_ne : (Nat.factorial (b₁.occ v) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hocc2_ne : (Nat.factorial (b₂.occ 0) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hb_ne : (b.occFact : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.occFact_pos.ne'
  have hb1_ne : (b₁.occFact : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b₁.occFact_pos.ne'
  have hb2_ne : (b₂.occFact : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b₂.occFact_pos.ne'
  have hfact : (b.occFact : ℂ) *
      ((Nat.factorial (b₁.occ v) : ℂ) * (Nat.factorial (b₂.occ 0) : ℂ)) =
      (Nat.factorial (b.occ v) : ℂ) * ((b₁.occFact : ℂ) * (b₂.occFact : ℂ)) := by
    exact_mod_cast occFact_bConcat_eq b₁ b₂
  have hprod : (Nat.factorial (b.occ v) : ℂ) * ((∑ τ₂, f₂ τ₂) * ∑ τ₁, f₁ τ₁) =
      ((Nat.factorial (b₁.occ v) : ℂ) * (Nat.factorial (b₂.occ 0) : ℂ)) * ∑ τ ∈ Good, f τ := by
    have hp := hsum_prod1.symm.trans hsum_prod2; rw [hblock] at hp; simpa using hp
  have hcross : (∑ τ ∈ Good, f τ) * ((b₂.occFact : ℂ) * (b₁.occFact : ℂ)) =
      (b.occFact : ℂ) * ((∑ τ₂, f₂ τ₂) * ∑ τ₁, f₁ τ₁) := by
    refine mul_left_cancel₀ (mul_ne_zero hocc1_ne hocc2_ne) ?_
    calc ((Nat.factorial (b₁.occ v) : ℂ) * (Nat.factorial (b₂.occ 0) : ℂ)) *
          ((∑ τ ∈ Good, f τ) * ((b₂.occFact : ℂ) * (b₁.occFact : ℂ)))
        = (((Nat.factorial (b₁.occ v) : ℂ) * (Nat.factorial (b₂.occ 0) : ℂ)) * ∑ τ ∈ Good, f τ) *
            ((b₁.occFact : ℂ) * (b₂.occFact : ℂ)) := by ring
      _ = ((Nat.factorial (b.occ v) : ℂ) * ((b₁.occFact : ℂ) * (b₂.occFact : ℂ))) *
            ((∑ τ₂, f₂ τ₂) * ∑ τ₁, f₁ τ₁) := by rw [← hprod]; ring
      _ = ((Nat.factorial (b₁.occ v) : ℂ) * (Nat.factorial (b₂.occ 0) : ℂ)) *
            ((b.occFact : ℂ) * ((∑ τ₂, f₂ τ₂) * ∑ τ₁, f₁ τ₁)) := by rw [← hfact]; ring
  calc (1 / (b.occFact : ℂ)) * ∑ τ ∈ Good, f τ
      = (∑ τ ∈ Good, f τ) / (b.occFact : ℂ) := by ring
    _ = ((∑ τ₂, f₂ τ₂) * ∑ τ₁, f₁ τ₁) / ((b₂.occFact : ℂ) * (b₁.occFact : ℂ)) :=
        (div_eq_div_iff hb_ne (mul_ne_zero hb2_ne hb1_ne)).mpr (hcross.trans (mul_comm _ _))
    _ = ((1 / (b₂.occFact : ℂ)) * ∑ τ₂, f₂ τ₂) *
          ((1 / (b₁.occFact : ℂ)) * ∑ τ₁, f₁ τ₁) := by ring

end FactorizationTheorem

end

end Papers.arxiv_2601_12165
