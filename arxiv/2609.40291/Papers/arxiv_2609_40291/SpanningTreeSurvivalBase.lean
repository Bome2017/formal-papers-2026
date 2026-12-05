module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2609_40291.EulerianProjector
public import Papers.arxiv_2609_40291.TreeContraction
public import Papers.arxiv_2609_40291.TreePosets

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sign-Weighted Word Sums and Recursive Spanning-Tree Lie Polynomials

This module provides the foundational definitions and basic structural properties for Appendix C
(`spanningtreesnotshufflessection`) and Section 5.2 (`eq:reference-sign-word-sum`) of
`arXiv:2609.40291v1`, under standard Lean axioms:

- Sign-weighted permutation coefficient `signOrderGraph`, sign-weighted word sum `signWordSum`
  (`F_g`), bridge to `orderSign` over `ℝ`, involution/squaring identities, and sign change under
  single-edge reversal `flipEdge`.
- Subset-indexed bijection words `wordOfBij`, induced sign coefficient `signOrderBij`, induced
  sign-weighted word sum `signWordSumOn`, and identification `signWordSumOn_univ`.
- Finite tree leaf existence `exists_leaf_induce_tree`, leaf-deletion preservation of `IsTree`,
  and recursive spanning-tree Lie polynomial `treeLiePolyOn` / `treeLiePoly` (`L_T`), proved to
  lie in `lieSpan R (Fin n)`.

## Main declarations

- `Papers.«arxiv-2609.40291».signOrderGraph`, `Papers.«arxiv-2609.40291».signWordSum`,
  `Papers.«arxiv-2609.40291».signOrderGraph_flipEdge`,
  `Papers.«arxiv-2609.40291».signWordSum_flipEdge`.
- `Papers.«arxiv-2609.40291».wordOfBij`, `Papers.«arxiv-2609.40291».signOrderBij`,
  `Papers.«arxiv-2609.40291».signWordSumOn`, `Papers.«arxiv-2609.40291».signWordSumOn_univ`.
- `Papers.«arxiv-2609.40291».exists_leaf_induce_tree`,
  `Papers.«arxiv-2609.40291».treeLeaf`, `Papers.«arxiv-2609.40291».treeLeafNeighbor`,
  `Papers.«arxiv-2609.40291».isTree_erase_of_leaf`,
  `Papers.«arxiv-2609.40291».isTree_erase_treeLeaf`,
  `Papers.«arxiv-2609.40291».treeLiePolyOn`, `Papers.«arxiv-2609.40291».treeLiePoly`,
  `Papers.«arxiv-2609.40291».treeLiePolyOn_mem_lieSpan`,
  `Papers.«arxiv-2609.40291».treeLiePoly_mem_lieSpan`.

## Source correspondence

- `arXiv:2609.40291v1`, Section 5.2 (`eq:reference-sign-word-sum`) and Appendix C
  (`spanningtreesnotshufflessection`, `eq:TreeLieRecursiveDefinition`, `lines 4051–4160`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators

/-! ### Sign-weighted word sum of an oriented multigraph -/

/-- Sign weight `ϵ_g(ρ) = ∏_{i, j} s_ρ(i, j)^{dirMult i j}` assigned to a permutation
`ρ : Equiv.Perm (Fin n)` by an oriented multigraph `g`. -/
def signOrderGraph (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (ρ : Equiv.Perm (Fin n)) : R :=
  ∏ i : Fin n, ∏ j : Fin n, (if ρ⁻¹ i < ρ⁻¹ j then (1 : R) else -1) ^ g.dirMult i j

/-- Unfolding characterization of `signOrderGraph`. -/
lemma signOrderGraph_def (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (ρ : Equiv.Perm (Fin n)) :
    signOrderGraph R g ρ =
      ∏ i : Fin n, ∏ j : Fin n, (if ρ⁻¹ i < ρ⁻¹ j then (1 : R) else -1) ^ g.dirMult i j := by
  rfl

/-- Evaluation of `signOrderGraph` on zero vertices. -/
@[simp]
lemma signOrderGraph_zero (R : Type*) [CommRing R] (g : OrientedMultigraph 0)
    (ρ : Equiv.Perm (Fin 0)) : signOrderGraph R g ρ = 1 := by
  simp [signOrderGraph_def]

/-- Evaluation of `signOrderGraph` on a single vertex. -/
@[simp]
lemma signOrderGraph_one (R : Type*) [CommRing R] (g : OrientedMultigraph 1)
    (ρ : Equiv.Perm (Fin 1)) : signOrderGraph R g ρ = 1 := by
  simp [signOrderGraph_def, g.loopless]

/-- Bridge expressing `signOrderGraph ℝ g ρ` as the product of `orderSign ρ i j` powers. -/
theorem signOrderGraph_eq_prod_orderSign {n : ℕ} (g : OrientedMultigraph n)
    (ρ : Equiv.Perm (Fin n)) :
    signOrderGraph ℝ g ρ = ∏ i : Fin n, ∏ j : Fin n, orderSign ρ i j ^ g.dirMult i j := by
  rw [signOrderGraph_def]
  simp_rw [orderSign_def]

/-- Every `signOrderGraph` coefficient squares to `1`. -/
@[simp]
theorem signOrderGraph_mul_self (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (ρ : Equiv.Perm (Fin n)) :
    signOrderGraph R g ρ * signOrderGraph R g ρ = 1 := by
  rw [signOrderGraph_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [← mul_pow]
  split_ifs <;> simp

/-- Every `signOrderGraph` coefficient satisfies `ϵ_g(ρ)^2 = 1`. -/
@[simp]
theorem signOrderGraph_sq (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (ρ : Equiv.Perm (Fin n)) :
    signOrderGraph R g ρ ^ 2 = 1 := by
  rw [sq, signOrderGraph_mul_self]

/-- Reversing the edges between vertices `u` and `v` multiplies `signOrderGraph` by
`(-1) ^ g.underlying.mult u v`. -/
theorem signOrderGraph_flipEdge (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (u v : Fin n) (ρ : Equiv.Perm (Fin n)) :
    signOrderGraph R (flipEdge g u v) ρ =
      (-1 : R) ^ g.underlying.mult u v * signOrderGraph R g ρ := by
  rcases eq_or_ne u v with rfl | huv
  · have hflip : flipEdge g u u = g := by
      ext i j
      simp only [flipEdge_dirMult]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · rfl
    simp [hflip]
  · let s (i j : Fin n) : R := if ρ⁻¹ i < ρ⁻¹ j then (1 : R) else -1
    have hs_opp : s v u = -s u v := by
      have hne : ρ⁻¹ u ≠ ρ⁻¹ v := ρ⁻¹.injective.ne huv
      dsimp only [s]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬ ρ⁻¹ v < ρ⁻¹ u := not_lt.mpr hlt.le
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      · have hnot : ¬ ρ⁻¹ u < ρ⁻¹ v := not_lt.mpr hgt.le
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot, neg_neg]
    let pairSet : Finset (Fin n × Fin n) := {(u, v), (v, u)}
    have hpair_ne : ((u, v) : Fin n × Fin n) ≠ (v, u) := fun h ↦ huv (Prod.mk.inj h).1
    have hprod_split : ∀ h : OrientedMultigraph n,
        signOrderGraph R h ρ =
          (∏ p ∈ pairSet, s p.1 p.2 ^ h.dirMult p.1 p.2) *
            ∏ p ∈ Finset.univ \ pairSet, s p.1 p.2 ^ h.dirMult p.1 p.2 := by
      intro h
      rw [signOrderGraph_def, ← Finset.prod_product']
      have hsub : pairSet ⊆ (Finset.univ : Finset (Fin n × Fin n)) := Finset.subset_univ _
      rw [Finset.univ_product_univ]
      dsimp only [s]
      rw [← Finset.prod_sdiff hsub, mul_comm]
    have hrest :
        (∏ p ∈ Finset.univ \ pairSet, s p.1 p.2 ^ (flipEdge g u v).dirMult p.1 p.2) =
          ∏ p ∈ Finset.univ \ pairSet, s p.1 p.2 ^ g.dirMult p.1 p.2 := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, pairSet, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff, not_or] at hp
      have hnot : ¬ ((p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hp.1 ⟨h1, h2⟩
        · exact hp.2 ⟨h1, h2⟩
      simp [flipEdge_dirMult, hnot]
    have hpair :
        (∏ p ∈ pairSet, s p.1 p.2 ^ (flipEdge g u v).dirMult p.1 p.2) =
          (-1 : R) ^ g.underlying.mult u v * ∏ p ∈ pairSet, s p.1 p.2 ^ g.dirMult p.1 p.2 := by
      simp only [pairSet, Finset.prod_pair hpair_ne, flipEdge_dirMult, huv, huv.symm, and_self,
        or_false, false_or, ite_true, OrientedMultigraph.underlying_mult]
      rw [hs_opp, neg_eq_neg_one_mul (s u v), mul_pow, mul_pow, pow_add]
      have hsq : (-1 : R) ^ g.dirMult v u * (-1 : R) ^ g.dirMult v u = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        s u v ^ g.dirMult v u * ((-1 : R) ^ g.dirMult u v * s u v ^ g.dirMult u v)
          = ((-1 : R) ^ g.dirMult u v * 1) *
              (s u v ^ g.dirMult u v * s u v ^ g.dirMult v u) := by
              ring
        _ = ((-1 : R) ^ g.dirMult u v *
                ((-1 : R) ^ g.dirMult v u * (-1 : R) ^ g.dirMult v u)) *
              (s u v ^ g.dirMult u v * s u v ^ g.dirMult v u) := by
              rw [hsq]
        _ = (-1 : R) ^ g.dirMult u v * (-1 : R) ^ g.dirMult v u *
              (s u v ^ g.dirMult u v *
                ((-1 : R) ^ g.dirMult v u * s u v ^ g.dirMult v u)) := by
              ring
    rw [hprod_split (flipEdge g u v), hprod_split g, hrest, hpair, mul_assoc]

/-- Reversing a single simple edge (`g.underlying.mult u v = 1`) negates `signOrderGraph`. -/
theorem signOrderGraph_flipEdge_of_mult_one (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) {u v : Fin n} (hmult : g.underlying.mult u v = 1)
    (ρ : Equiv.Perm (Fin n)) :
    signOrderGraph R (flipEdge g u v) ρ = -signOrderGraph R g ρ := by
  rw [signOrderGraph_flipEdge, hmult, pow_one, neg_one_mul]

/-- Sign-weighted word sum `F_g = ∑_{ρ ∈ S_n} ϵ_g(ρ) w_ρ` associated with an oriented multigraph
`g` (`eq:reference-sign-word-sum`). -/
noncomputable def signWordSum (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n) :
    FreeAlgebra R (Fin n) :=
  ∑ ρ : Equiv.Perm (Fin n), signOrderGraph R g ρ • wordOfPerm R ρ

/-- Unfolding characterization of `signWordSum`. -/
lemma signWordSum_def (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n) :
    signWordSum R g = ∑ ρ : Equiv.Perm (Fin n), signOrderGraph R g ρ • wordOfPerm R ρ := by
  rfl

/-- On zero vertices, `signWordSum R g = 1`. -/
@[simp]
theorem signWordSum_zero (R : Type*) [CommRing R] (g : OrientedMultigraph 0) :
    signWordSum R g = 1 := by
  rw [signWordSum_def, Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0))]
  simp

/-- On one vertex, `signWordSum R g = FreeAlgebra.ι R 0` (Appendix C base case). -/
@[simp]
theorem signWordSum_one (R : Type*) [CommRing R] (g : OrientedMultigraph 1) :
    signWordSum R g = FreeAlgebra.ι R 0 := by
  rw [signWordSum_def, Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)),
    signOrderGraph_one, one_smul, wordOfPerm_def, wordOfTuple_def,
    List.ofFn_succ, List.ofFn_zero]
  have h1 : FreeMonoid.ofList [(1 : Equiv.Perm (Fin 1)) 0] = FreeMonoid.of (0 : Fin 1) := rfl
  rw [h1, wordBasis_of]

/-- Reversing the edges between `u` and `v` scales `signWordSum` by
`(-1) ^ g.underlying.mult u v`. -/
theorem signWordSum_flipEdge (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (u v : Fin n) :
    signWordSum R (flipEdge g u v) = (-1 : R) ^ g.underlying.mult u v • signWordSum R g := by
  simp only [signWordSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [signOrderGraph_flipEdge, mul_smul]

/-- `signWordSum R g` lies in the multilinear subspace `multilinearSubspace R n`. -/
theorem signWordSum_mem_multilinearSubspace (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) : signWordSum R g ∈ multilinearSubspace R n :=
  Submodule.sum_mem _ fun ρ _ ↦ Submodule.smul_mem _ _ (wordOfPerm_mem_multilinearSubspace R ρ)

/-- For `n ≥ 1`, `signWordSum R g` has vanishing constant term `ε(F_g) = 0`. -/
@[simp]
theorem wordEpsilon_signWordSum (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (g : OrientedMultigraph n) : wordEpsilon R (Fin n) (signWordSum R g) = 0 := by
  rw [signWordSum_def, map_sum]
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  rw [map_smul, wordEpsilon_wordOfPerm R hn ρ, smul_zero]

/-! ### Subset-indexed words, induced tree sign sum, and recursive Lie polynomial -/

/-- Multilinear word on the vertex subset `S : Finset (Fin n)` ordered by a bijection
`e : Fin S.card ≃ S`. -/
noncomputable def wordOfBij (R : Type*) [CommRing R] {n : ℕ} {S : Finset (Fin n)}
    (e : Fin S.card ≃ S) : FreeAlgebra R (Fin n) :=
  wordOfTuple R fun k ↦ (e k).1

/-- Unfolding characterization of `wordOfBij`. -/
lemma wordOfBij_def (R : Type*) [CommRing R] {n : ℕ} {S : Finset (Fin n)}
    (e : Fin S.card ≃ S) :
    wordOfBij R e = wordOfTuple R (fun k ↦ (e k).1) := by
  rfl

/-- Orthonormality of subset-indexed bijection words under `wordPairing`. -/
@[simp]
theorem wordPairing_wordOfBij {R : Type*} [CommRing R] {n : ℕ} {S : Finset (Fin n)}
    (e₁ e₂ : Fin S.card ≃ S) :
    wordPairing (wordOfBij R e₁) (wordOfBij R e₂) = if e₁ = e₂ then 1 else 0 := by
  rw [wordOfBij_def, wordOfBij_def, wordPairing_wordOfTuple]
  have heq : (fun k ↦ (e₁ k).1) = (fun k ↦ (e₂ k).1) ↔ e₁ = e₂ := by
    constructor
    · intro h
      exact Equiv.ext fun k ↦ Subtype.ext (congr_fun h k)
    · intro h
      subst h
      rfl
  simp [heq]

/-- Sign weight `ϵ_{g|_S}(e)` assigned to a bijection `e : Fin S.card ≃ S`. -/
def signOrderBij (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (S : Finset (Fin n)) (e : Fin S.card ≃ S) : R :=
  ∏ i : S, ∏ j : S, (if e.symm i < e.symm j then (1 : R) else -1) ^ g.dirMult i.1 j.1

/-- Unfolding characterization of `signOrderBij`. -/
lemma signOrderBij_def (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (S : Finset (Fin n)) (e : Fin S.card ≃ S) :
    signOrderBij R g S e =
      ∏ i : S, ∏ j : S, (if e.symm i < e.symm j then (1 : R) else -1) ^ g.dirMult i.1 j.1 := by
  rfl

/-- On a singleton vertex set `{a}`, `signOrderBij` evaluates to `1`. -/
@[simp]
lemma signOrderBij_singleton (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (a : Fin n) (e : Fin ({a} : Finset (Fin n)).card ≃ ({a} : Finset (Fin n))) :
    signOrderBij R g {a} e = 1 := by
  rw [signOrderBij_def]
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
  have hi : i.1 = a := Finset.mem_singleton.mp i.2
  have hj : j.1 = a := Finset.mem_singleton.mp j.2
  rw [hi, hj, g.loopless a, pow_zero]

/-- Induced sign-weighted word sum `F_{g|_S} = ∑_{e : Fin |S| ≃ S} ϵ_{g|_S}(e) w_e`. -/
noncomputable def signWordSumOn (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (S : Finset (Fin n)) : FreeAlgebra R (Fin n) :=
  ∑ e : Fin S.card ≃ S, signOrderBij R g S e • wordOfBij R e

/-- Unfolding characterization of `signWordSumOn`. -/
lemma signWordSumOn_def (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (S : Finset (Fin n)) :
    signWordSumOn R g S = ∑ e : Fin S.card ≃ S, signOrderBij R g S e • wordOfBij R e := by
  rfl

private lemma wordOfTuple_cast {R A : Type*} [CommRing R] {m k : ℕ} (h : m = k)
    (u : Fin k → A) : wordOfTuple R (u ∘ Fin.cast h) = wordOfTuple R u := by
  subst h
  rfl

private lemma wordOfTuple_one (R : Type*) [CommRing R] {A : Type*} (u : Fin 1 → A) :
    wordOfTuple R u = FreeAlgebra.ι R (u 0) := by
  rw [wordOfTuple_def, List.ofFn_succ, List.ofFn_zero]
  have h1 : FreeMonoid.ofList [u 0] = FreeMonoid.of (u 0) := rfl
  rw [h1, wordBasis_of]

/-- On a singleton vertex set `{a}`, `signWordSumOn` evaluates to the single letter `ι a`. -/
@[simp]
theorem signWordSumOn_singleton (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (a : Fin n) : signWordSumOn R g {a} = FreeAlgebra.ι R a := by
  let e₀ : Fin ({a} : Finset (Fin n)).card ≃ ({a} : Finset (Fin n)) :=
    { toFun := fun _ ↦ ⟨a, Finset.mem_singleton_self a⟩
      invFun := fun _ ↦ ⟨0, by simp⟩
      left_inv := fun k ↦ by
        have hc : ({a} : Finset (Fin n)).card = 1 := Finset.card_singleton a
        have hk : (k : ℕ) < 1 := hc ▸ k.isLt
        exact Fin.ext (by omega)
      right_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm }
  have : Subsingleton (Fin ({a} : Finset (Fin n)).card ≃ ({a} : Finset (Fin n))) :=
    ⟨fun e₁ e₂ ↦ Equiv.ext fun k ↦ Subtype.ext
      ((Finset.mem_singleton.mp (e₁ k).2).trans (Finset.mem_singleton.mp (e₂ k).2).symm)⟩
  rw [signWordSumOn_def, Fintype.sum_subsingleton _ e₀, signOrderBij_singleton, one_smul,
    wordOfBij_def]
  have hc : ({a} : Finset (Fin n)).card = 1 := Finset.card_singleton a
  have hu : (fun k ↦ (e₀ k).1) = (fun _ : Fin 1 ↦ a) ∘ Fin.cast hc := by ext k; rfl
  rw [hu, wordOfTuple_cast, wordOfTuple_one]

/-- On `Finset.univ`, `signWordSumOn` coincides with `signWordSum`. -/
theorem signWordSumOn_univ (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n) :
    signWordSumOn R g Finset.univ = signWordSum R g := by
  have hc : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  let finUniv : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n :=
    { toFun := Fin.cast hc
      invFun := Fin.cast hc.symm
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let subUniv : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let φ : (Fin (Finset.univ : Finset (Fin n)).card ≃ (Finset.univ : Finset (Fin n))) ≃
      Equiv.Perm (Fin n) :=
    { toFun := fun e ↦ (finUniv.symm.trans e).trans subUniv
      invFun := fun ρ ↦ (finUniv.trans ρ).trans subUniv.symm
      left_inv := fun e ↦ Equiv.ext fun k ↦ by
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      right_inv := fun ρ ↦ Equiv.ext fun k ↦ by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply] }
  rw [signWordSumOn_def, signWordSum_def]
  refine Fintype.sum_equiv φ _ _ fun e ↦ ?_
  have hword : wordOfBij R e = wordOfPerm R (φ e) := by
    have hcomp : (fun k ↦ (e k).1) = (⇑(φ e)) ∘ Fin.cast hc := funext fun k ↦ by
      change (e k).1 = subUniv (e (finUniv.symm (Fin.cast hc k)))
      have hfin : finUniv.symm (Fin.cast hc k) = k := Fin.ext rfl
      rw [hfin]
      rfl
    rw [wordOfBij_def, wordOfPerm_def, hcomp, wordOfTuple_cast]
  have hsign : signOrderBij R g Finset.univ e = signOrderGraph R g (φ e) := by
    rw [signOrderBij_def, signOrderGraph_def]
    refine Fintype.prod_equiv subUniv _ _ fun i ↦ Fintype.prod_equiv subUniv _ _ fun j ↦ ?_
    have h1 : (φ e)⁻¹ (subUniv i) = finUniv (e.symm i) := by
      change ((finUniv.symm.trans e).trans subUniv).symm (subUniv i) = finUniv (e.symm i)
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    have h2 : (φ e)⁻¹ (subUniv j) = finUniv (e.symm j) := by
      change ((finUniv.symm.trans e).trans subUniv).symm (subUniv j) = finUniv (e.symm j)
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    have hlt : e.symm i < e.symm j ↔ (φ e)⁻¹ (subUniv i) < (φ e)⁻¹ (subUniv j) := by
      rw [h1, h2]
      simp only [Fin.lt_def, finUniv, Equiv.coe_fn_mk, Fin.val_cast]
    simp only [subUniv, Equiv.coe_fn_mk, hlt]
  rw [hword, hsign]

/-- Every induced finite tree on `S` with `|S| ≥ 2` admits a leaf `ℓ ∈ S` with a unique neighbor
`v ∈ S.erase ℓ`. -/
theorem exists_leaf_induce_tree {n : ℕ} (g : OrientedMultigraph n) (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree) (h2 : 2 ≤ S.card) :
    ∃ ℓ ∈ S, ∃! v, v ∈ S.erase ℓ ∧ g.underlying.toSimpleGraph.Adj ℓ v := by
  classical
  have hcard : Fintype.card ↥(S : Set (Fin n)) = S.card := by simp
  have : Nontrivial ↥(S : Set (Fin n)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨ℓs, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hdeg
  obtain ⟨vs, hadj, huniq⟩ := hdeg
  have hne : vs.1 ≠ ℓs.1 := fun h ↦ hadj.ne (Subtype.ext h.symm)
  refine ⟨ℓs.1, ℓs.2, vs.1, ⟨Finset.mem_erase.mpr ⟨hne, vs.2⟩, hadj⟩, ?_⟩
  rintro w ⟨hwE, hwadj⟩
  exact congr_arg Subtype.val (huniq ⟨w, Finset.mem_of_mem_erase hwE⟩ hwadj)

/-- Chosen leaf of an induced tree `S` with `2 ≤ S.card`. -/
noncomputable def treeLeaf {n : ℕ} (g : OrientedMultigraph n) (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree) (h2 : 2 ≤ S.card) :
    Fin n :=
  (exists_leaf_induce_tree g S hT h2).choose

lemma treeLeaf_mem {n : ℕ} (g : OrientedMultigraph n) (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree) (h2 : 2 ≤ S.card) :
    treeLeaf g S hT h2 ∈ S :=
  (exists_leaf_induce_tree g S hT h2).choose_spec.1

/-- Unique neighbor in `S.erase (treeLeaf g S hT h2)` adjacent to `treeLeaf g S hT h2`. -/
noncomputable def treeLeafNeighbor {n : ℕ} (g : OrientedMultigraph n) (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree) (h2 : 2 ≤ S.card) :
    Fin n :=
  (exists_leaf_induce_tree g S hT h2).choose_spec.2.choose

lemma treeLeafNeighbor_mem {n : ℕ} (g : OrientedMultigraph n) (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree) (h2 : 2 ≤ S.card) :
    treeLeafNeighbor g S hT h2 ∈ S.erase (treeLeaf g S hT h2) :=
  (exists_leaf_induce_tree g S hT h2).choose_spec.2.choose_spec.1.1

lemma treeLeafNeighbor_adj {n : ℕ} (g : OrientedMultigraph n) (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree) (h2 : 2 ≤ S.card) :
    g.underlying.toSimpleGraph.Adj (treeLeaf g S hT h2) (treeLeafNeighbor g S hT h2) :=
  (exists_leaf_induce_tree g S hT h2).choose_spec.2.choose_spec.1.2

lemma treeLeafNeighbor_unique {n : ℕ} (g : OrientedMultigraph n) (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree) (h2 : 2 ≤ S.card)
    {w : Fin n} (hw : w ∈ S.erase (treeLeaf g S hT h2))
    (hadj : g.underlying.toSimpleGraph.Adj (treeLeaf g S hT h2) w) :
    w = treeLeafNeighbor g S hT h2 :=
  (exists_leaf_induce_tree g S hT h2).choose_spec.2.choose_spec.2 w ⟨hw, hadj⟩

/-- Erasing a degree-one leaf `ℓ` from an induced finite tree preserves the induced tree
property on `S.erase ℓ`. -/
theorem isTree_erase_of_leaf {n : ℕ} (g : OrientedMultigraph n) (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree) {ℓ : Fin n}
    (hℓS : ℓ ∈ S) (hleaf : ∃! v, v ∈ S.erase ℓ ∧ g.underlying.toSimpleGraph.Adj ℓ v) :
    (g.underlying.toSimpleGraph.induce ((S.erase ℓ : Finset (Fin n)) : Set (Fin n))).IsTree := by
  classical
  let G := g.underlying.toSimpleGraph.induce (S : Set (Fin n))
  let ℓs : ↥(S : Set (Fin n)) := ⟨ℓ, hℓS⟩
  have hdeg : G.degree ℓs = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    obtain ⟨v, ⟨hvE, hadj⟩, hv_uniq⟩ := hleaf
    refine ⟨⟨v, Finset.mem_of_mem_erase hvE⟩, hadj, fun w hw ↦ Subtype.ext ?_⟩
    exact hv_uniq w.1
      ⟨Finset.mem_erase.mpr ⟨fun heq ↦ hw.ne (Subtype.ext heq.symm), w.2⟩, hw⟩
  have hcompl : (G.induce ({ℓs}ᶜ : Set ↥(S : Set (Fin n)))).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
  let φ : G.induce ({ℓs}ᶜ : Set ↥(S : Set (Fin n))) ≃g
      g.underlying.toSimpleGraph.induce ((S.erase ℓ : Finset (Fin n)) : Set (Fin n)) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_erase.mpr
        ⟨fun heq ↦ x.2 (Set.mem_singleton_iff.mpr (Subtype.ext heq)), x.1.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
        fun hmem ↦ (Finset.mem_erase.mp y.2).1
          (congr_arg Subtype.val (Set.mem_singleton_iff.mp hmem))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact φ.isTree_iff.mp hcompl

/-- Erasing `treeLeaf g S hT h2` preserves the induced tree property. -/
theorem isTree_erase_treeLeaf {n : ℕ} (g : OrientedMultigraph n) (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree) (h2 : 2 ≤ S.card) :
    (g.underlying.toSimpleGraph.induce
      ((S.erase (treeLeaf g S hT h2) : Finset (Fin n)) : Set (Fin n))).IsTree :=
  isTree_erase_of_leaf g S hT (treeLeaf_mem g S hT h2)
    (exists_leaf_induce_tree g S hT h2).choose_spec.2

/-- Recursive Lie polynomial `L_{g|_S}` associated with an induced oriented tree on `S`
(`eq:TreeLieRecursiveDefinition`). -/
noncomputable def treeLiePolyOn (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (S : Finset (Fin n)) : FreeAlgebra R (Fin n) :=
  if hS1 : S.card = 1 then
    FreeAlgebra.ι R (Finset.card_eq_one.mp hS1).choose
  else
    @dite _ ((g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree ∧ 2 ≤ S.card)
      (Classical.propDecidable _)
      (fun hT ↦
        let ℓ := treeLeaf g S hT.1 hT.2
        let v := treeLeafNeighbor g S hT.1 hT.2
        have _hcard : (S.erase ℓ).card < S.card :=
          Finset.card_erase_lt_of_mem (treeLeaf_mem g S hT.1 hT.2)
        let sub := treeLiePolyOn R g (S.erase ℓ)
        if 0 < g.dirMult ℓ v then ⁅FreeAlgebra.ι R ℓ, sub⁆
        else ⁅sub, FreeAlgebra.ι R ℓ⁆)
      (fun _ ↦ 0)
termination_by S.card

/-- On the empty set, `treeLiePolyOn` evaluates to `0`. -/
@[simp]
theorem treeLiePolyOn_empty (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n) :
    treeLiePolyOn R g ∅ = 0 := by
  rw [treeLiePolyOn]
  simp

/-- On a singleton `{a}`, `treeLiePolyOn` evaluates to `FreeAlgebra.ι R a`
(Appendix C base case). -/
@[simp]
theorem treeLiePolyOn_singleton (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (a : Fin n) : treeLiePolyOn R g {a} = FreeAlgebra.ι R a := by
  rw [treeLiePolyOn]
  have h1 : ({a} : Finset (Fin n)).card = 1 := Finset.card_singleton a
  rw [dite_eq_left h1]
  have hch := (Finset.card_eq_one.mp h1).choose_spec
  have heq : (Finset.card_eq_one.mp h1).choose = a :=
    (Finset.singleton_injective hch).symm
  rw [heq]

/-- Recursive Lie-bracket equation for `treeLiePolyOn` on an induced tree with `2 ≤ S.card`
(`eq:TreeLieRecursiveDefinition`). -/
theorem treeLiePolyOn_step (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree) (h2 : 2 ≤ S.card) :
    treeLiePolyOn R g S =
      if 0 < g.dirMult (treeLeaf g S hT h2) (treeLeafNeighbor g S hT h2) then
        ⁅FreeAlgebra.ι R (treeLeaf g S hT h2),
          treeLiePolyOn R g (S.erase (treeLeaf g S hT h2))⁆
      else
        ⁅treeLiePolyOn R g (S.erase (treeLeaf g S hT h2)),
          FreeAlgebra.ι R (treeLeaf g S hT h2)⁆ := by
  have hS1 : S.card ≠ 1 := by omega
  conv_lhs => rw [treeLiePolyOn]
  rw [dite_eq_right hS1, dite_eq_left ⟨hT, h2⟩]

/-- Outside singletons and induced trees of cardinality at least `2`, `treeLiePolyOn` is `0`. -/
theorem treeLiePolyOn_eq_zero (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (S : Finset (Fin n)) (h1 : S.card ≠ 1)
    (hT : ¬ ((g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree ∧ 2 ≤ S.card)) :
    treeLiePolyOn R g S = 0 := by
  conv_lhs => rw [treeLiePolyOn]
  rw [dite_eq_right h1, dite_eq_right hT]

/-- Recursive Lie polynomial `L_g = treeLiePolyOn R g Finset.univ` associated with an oriented
spanning tree `g`. -/
noncomputable def treeLiePoly (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n) :
    FreeAlgebra R (Fin n) :=
  treeLiePolyOn R g Finset.univ

/-- Unfolding characterization of `treeLiePoly`. -/
lemma treeLiePoly_def (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n) :
    treeLiePoly R g = treeLiePolyOn R g Finset.univ := by
  rfl

/-- `treeLiePolyOn R g S` belongs to the free Lie algebra `lieSpan R (Fin n)`. -/
theorem treeLiePolyOn_mem_lieSpan (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n)
    (S : Finset (Fin n)) : treeLiePolyOn R g S ∈ lieSpan R (Fin n) := by
  obtain ⟨k, hk⟩ : ∃ k, S.card = k := ⟨S.card, rfl⟩
  induction k using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    subst hk
    by_cases h1 : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      rw [treeLiePolyOn_singleton, lieSpan_def]
      exact LieSubalgebra.subset_lieSpan (Set.mem_range_self a)
    · by_cases hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree ∧ 2 ≤ S.card
      · rw [treeLiePolyOn_step R g S hT.1 hT.2]
        have hlt : (S.erase (treeLeaf g S hT.1 hT.2)).card < S.card :=
          Finset.card_erase_lt_of_mem (treeLeaf_mem g S hT.1 hT.2)
        have hsub : treeLiePolyOn R g (S.erase (treeLeaf g S hT.1 hT.2)) ∈ lieSpan R (Fin n) :=
          ih _ hlt _ rfl
        have hι : FreeAlgebra.ι R (treeLeaf g S hT.1 hT.2) ∈ lieSpan R (Fin n) := by
          rw [lieSpan_def]
          exact LieSubalgebra.subset_lieSpan (Set.mem_range_self _)
        split_ifs
        · exact (lieSpan R (Fin n)).lie_mem hι hsub
        · exact (lieSpan R (Fin n)).lie_mem hsub hι
      · rw [treeLiePolyOn, dite_eq_right h1, dite_eq_right hT]
        exact (lieSpan R (Fin n)).zero_mem

/-- `treeLiePoly R g` belongs to the free Lie algebra `lieSpan R (Fin n)`. -/
theorem treeLiePoly_mem_lieSpan (R : Type*) [CommRing R] {n : ℕ} (g : OrientedMultigraph n) :
    treeLiePoly R g ∈ lieSpan R (Fin n) :=
  treeLiePolyOn_mem_lieSpan R g Finset.univ

end Papers.arxiv_2609_40291
