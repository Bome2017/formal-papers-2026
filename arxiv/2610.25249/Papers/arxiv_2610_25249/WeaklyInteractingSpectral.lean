module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.GibbsConvergence
public import PaperLib.Combinatorics.Grid.IntLattice

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Lattice Volume Growth, Loewner Eigenvalue Monotonicity, and Non-Interacting Spectral Counting

This helper module provides the graph-theoretic and spectral building blocks used in
`WeaklyInteracting.lean` for Theorem 4.1 of Henheik–Lemm–Wessel
(`arXiv:2610.25249v1`) under standard Lean axioms:

- **Lattice graph on `ℤ^D` and polynomial volume growth (`\eqref{eq:dimension}`)**:
  `SimpleGraph.intLatticeGraph D` (`PaperLib.Combinatorics.Grid.IntLattice`),
  `latticeInducedGraph Λ`, and `latticeInducedGraph_isVolumeGrowthGraph`, showing that every
  finite connected induced subgraph `Λ ⋐ ℤ^D` (`1 ≤ D`) lies in `\mathcal{G}(D, 3^D)`.
- **Loewner monotonicity and scaling of sorted eigenvalues**:
  `eigenvalues₀_mono_of_le` (`A ≤ B → λ_k(A) ≤ λ_k(B)` via Courant–Fischer min–max) and
  `eigenvalues₀_smul_of_nonneg` (`c ≥ 0 → λ_k(c A) = c λ_k(A)`), plus unitary conjugation
  invariance `eigenvalues₀_unitary_conj` and diagonal eigenvalue counting
  `card_eigenvalues₀_diagonal_eq`.
- **Non-interacting product-Hamiltonian spectral counting (`\eqref{eq:cledosest1}`)**:
  `card_eigenvalues₀_lt_noninteracting_le` and `sum_choose_mul_pow_le_one_add_exp`, bounding
  the number of eigenvalues of `H_{\mathrm{non}}^{\Lambda'}` in `[0, k)` by
  `1 + \mathbf{1}_{k \ge 2} e^{q-1} |\Lambda'|^k`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Lattice Graph on `ℤ^D` and Polynomial Volume Growth -/

section LatticeVolumeGrowth

/-- The induced subgraph of `SimpleGraph.intLatticeGraph D` on a finite subset
`Λ : Finset (Fin D → ℤ)`. -/
def latticeInducedGraph {D : ℕ} (Λ : Finset (Fin D → ℤ)) : SimpleGraph Λ :=
  (SimpleGraph.intLatticeGraph D).induce (Λ : Set (Fin D → ℤ))

/-- In a connected induced lattice subgraph `Λ ⋐ ℤ^D`, coordinate differences are bounded by
the induced graph distance. -/
theorem coord_natAbs_sub_le_dist {D : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) (x y : Λ) (i : Fin D) :
    Int.natAbs (x.1 i - y.1 i) ≤ (latticeInducedGraph Λ).dist x y := by
  obtain ⟨p, hp⟩ := hΛ.exists_walk_length_eq_dist x y
  have h1 : Combinatorics.Grid.intL1Dist x.1 y.1 ≤ (latticeInducedGraph Λ).dist x y :=
    (SimpleGraph.intL1Dist_le_walk_length
      (p.map (SimpleGraph.Embedding.induce (Λ : Set (Fin D → ℤ))).toHom)).trans_eq
      (by rw [SimpleGraph.Walk.length_map, hp]; rfl)
  exact (Combinatorics.Grid.intLInfDist_le_iff.mp
    ((Combinatorics.Grid.intLInfDist_le_intL1Dist x.1 y.1).trans h1)) i

/-- Every finite connected induced subgraph `Λ ⋐ ℤ^D` (`1 ≤ D`) satisfies the polynomial volume
growth bound `\mathcal{G}(D, 3^D)` (`\eqref{eq:dimension}`), uniformly in `Λ`. -/
theorem latticeInducedGraph_isVolumeGrowthGraph {D : ℕ} (_hD : 1 ≤ D) :
    ∃ Cvol > 0, ∀ (Λ : Finset (Fin D → ℤ)) [Nonempty Λ],
      IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ →
      IsVolumeGrowthGraph (latticeInducedGraph Λ) D Cvol := by
  refine ⟨(3 : ℝ) ^ D, by positivity, ?_⟩
  intro Λ _ hΛ
  change QuantumSpin.IsVolumeGrowthGraph (latticeInducedGraph Λ) D ((3 : ℝ) ^ D)
  rw [QuantumSpin.isVolumeGrowthGraph_def]
  intro x r hr
  by_cases hr1 : r < 1
  · have hsub : graphBall (latticeInducedGraph Λ) r x ⊆ {x} := by
      intro y hy
      rw [QuantumSpin.mem_graphBall_iff] at hy
      have hdist0 : (latticeInducedGraph Λ).dist x y = 0 := by
        have hlt1 : ((latticeInducedGraph Λ).dist x y : ℝ) < ((1 : ℕ) : ℝ) := by
          simpa using lt_of_le_of_lt hy hr1
        exact Nat.lt_one_iff.mp (Nat.cast_lt.mp hlt1)
      have hxy : x = y := hΛ.dist_eq_zero_iff.mp hdist0
      exact Finset.mem_singleton.mpr hxy.symm
    have hcard_le1 : ((graphBall (latticeInducedGraph Λ) r x).card : ℝ) ≤ 1 := by
      have hle : (graphBall (latticeInducedGraph Λ) r x).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      exact_mod_cast hle
    have hnonneg : 0 ≤ (3 : ℝ) ^ D * r ^ D := by positivity
    linarith
  · push Not at hr1
    let R : ℕ := Nat.floor r
    have hR1 : 1 ≤ R := Nat.le_floor (by exact_mod_cast hr1 : ((1 : ℕ) : ℝ) ≤ r)
    have hRr : (R : ℝ) ≤ r := Nat.floor_le hr.le
    let box : Finset (Fin D → ℤ) :=
      Fintype.piFinset fun i : Fin D => Finset.Icc (x.1 i - (R : ℤ)) (x.1 i + (R : ℤ))
    have hmap_sub : (graphBall (latticeInducedGraph Λ) r x).image Subtype.val ⊆ box := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [QuantumSpin.mem_graphBall_iff] at hy
      have hdist_le : (latticeInducedGraph Λ).dist x y ≤ R := Nat.le_floor hy
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hcoord : Int.natAbs (x.1 i - y.1 i) ≤ R :=
        (coord_natAbs_sub_le_dist hΛ x y i).trans hdist_le
      have habs : |x.1 i - y.1 i| ≤ (R : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact Int.ofNat_le.mpr hcoord
      have hbounds : -(R : ℤ) ≤ x.1 i - y.1 i ∧ x.1 i - y.1 i ≤ (R : ℤ) := abs_le.mp habs
      omega
    have hbox_card : box.card ≤ 3 ^ D * R ^ D := by
      rw [Fintype.card_piFinset]
      have hside : ∀ i : Fin D, (Finset.Icc (x.1 i - (R : ℤ)) (x.1 i + (R : ℤ))).card ≤ 3 * R := by
        intro i
        simp only [Int.card_Icc]
        omega
      calc ∏ i : Fin D, (Finset.Icc (x.1 i - (R : ℤ)) (x.1 i + (R : ℤ))).card
          ≤ ∏ _i : Fin D, (3 * R) := Finset.prod_le_prod fun i _ => hside i
        _ = (3 * R) ^ D := by simp
        _ = 3 ^ D * R ^ D := mul_pow 3 R D
    have hball_card : (graphBall (latticeInducedGraph Λ) r x).card ≤ 3 ^ D * R ^ D := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact (Finset.card_le_card hmap_sub).trans hbox_card
    calc ((graphBall (latticeInducedGraph Λ) r x).card : ℝ)
        ≤ ((3 ^ D * R ^ D : ℕ) : ℝ) := Nat.cast_le.mpr hball_card
      _ = (3 : ℝ) ^ D * (R : ℝ) ^ D := by push_cast; ring
      _ ≤ (3 : ℝ) ^ D * r ^ D := by gcongr
      _ ≤ 1 + (3 : ℝ) ^ D * r ^ D := by linarith

end LatticeVolumeGrowth

/-! ### 2. Loewner Monotonicity, Scaling, and Unitary Invariance of Sorted Eigenvalues -/

section EigenvalueComparison

/-- **Loewner monotonicity of sorted eigenvalues**: if `A ≤ B` in `MatrixOrder` (i.e. `B - A` is
positive semidefinite), then `λ_k(A) ≤ λ_k(B)` for every sorted index `k`. -/
theorem eigenvalues₀_mono_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B)
    (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  simp only [Matrix.IsHermitian.eigenvalues₀]
  refine (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace (fun x => ?_) k
  have hpsd : (B - A).PosSemidef := hAB
  have hnonneg : 0 ≤ (star x.ofLp ⬝ᵥ ((B - A) *ᵥ x.ofLp)).re :=
    (hpsd.dotProduct_mulVec_nonneg x.ofLp).1
  have hinner_eq : ∀ M : Matrix ι ι ℂ, M.IsHermitian →
      RCLike.re (inner ℂ (Matrix.toEuclideanLin M x) x) =
        (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re := by
    intro M hM
    have hsym : (Matrix.toEuclideanLin M).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    rw [hsym x x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hinner_eq A hA, hinner_eq B hB]
  have hsub : star x.ofLp ⬝ᵥ ((B - A) *ᵥ x.ofLp) =
      star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) - star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [hsub, Complex.sub_re] at hnonneg
  linarith

/-- Nonnegative scalar multiplication scales every sorted eigenvalue of a Hermitian matrix by
`c`. -/
theorem eigenvalues₀_smul_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hcA : (c • A).IsHermitian) (k : Fin (Fintype.card ι)) :
    hcA.eigenvalues₀ k = c * hA.eigenvalues₀ k := by
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymcA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hcA
  let w := hsymA.eigenvectorBasis finrank_euclideanSpace
  have hw : ∀ i : Fin (Fintype.card ι),
      Matrix.toEuclideanLin (c • A) (w i) =
        ((c * hA.eigenvalues₀ i : ℝ) : ℂ) • w i := by
    intro i
    have hwi : Matrix.toEuclideanLin A (w i) = ((hA.eigenvalues₀ i : ℝ) : ℂ) • w i :=
      hsymA.apply_eigenvectorBasis finrank_euclideanSpace i
    have hlin : Matrix.toEuclideanLin (c • A) = c • Matrix.toEuclideanLin A := by
      ext v j
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum,
        mul_assoc]
    rw [hlin, LinearMap.smul_apply, hwi, ← smul_assoc, Complex.real_smul, Complex.ofReal_mul]
  have hanti : Antitone (fun i : Fin (Fintype.card ι) => c * hA.eigenvalues₀ i) :=
    fun i j hij => mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc
  have heq := hsymcA.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hanti hw
  simpa only [Matrix.IsHermitian.eigenvalues₀] using congrFun heq k

/-- Unitary conjugation preserves the sorted eigenvalues of a Hermitian matrix. -/
theorem eigenvalues₀_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) {D : Matrix ι ι ℂ} (hD : D.IsHermitian)
    (hUDU : ((U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hUDU.eigenvalues₀ k = hD.eigenvalues₀ k := by
  have hchar : ((U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ).charpoly = D.charpoly := by
    calc ((U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ).charpoly
        = ((U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * D)).charpoly :=
          Matrix.charpoly_mul_comm _ _
      _ = (((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * D).charpoly := by
          rw [Matrix.mul_assoc]
      _ = D.charpoly := by
          rw [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self U, Matrix.one_mul]
  have hlist : List.ofFn hUDU.eigenvalues₀ = List.ofFn hD.eigenvalues₀ := by
    rw [← hUDU.sort_roots_charpoly_eq_eigenvalues₀, ← hD.sort_roots_charpoly_eq_eigenvalues₀,
      hchar]
  exact congrFun (List.ofFn_injective hlist) k

/-- Counting sorted eigenvalues of a real diagonal Hermitian matrix in any decidable predicate `P`
coincides with counting diagonal entries satisfying `P`. -/
theorem card_eigenvalues₀_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hD : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).IsHermitian)
    (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin (Fintype.card ι) => P (hD.eigenvalues₀ j)).card =
      (Finset.univ.filter fun i : ι => P (d i)).card := by
  have hchar : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).charpoly =
      ∏ i : ι, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) :=
    Matrix.charpoly_diagonal _
  have hroots : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).charpoly.roots =
      Multiset.map (fun i : ι => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : List.ofFn hD.eigenvalues₀ = (Finset.univ.val.map d).sort (· ≥ ·) := by
    rw [← hD.sort_roots_charpoly_eq_eigenvalues₀, hroots, Multiset.map_map]
    rfl
  have hms : (List.ofFn hD.eigenvalues₀ : Multiset ℝ) = Finset.univ.val.map d := by
    rw [hsort, Multiset.sort_eq]
  have h1 : (Finset.univ.filter fun j : Fin (Fintype.card ι) => P (hD.eigenvalues₀ j)).card =
      ((List.ofFn hD.eigenvalues₀ : Multiset ℝ).filter P).card := by
    rw [Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter,
      List.countP_ofFn, Finset.card_filter, Finset.sum_boole]
    simp
  have h2 : (Finset.univ.filter fun i : ι => P (d i)).card =
      ((Finset.univ.val.map d).filter P).card := by
    rw [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
    rfl
  rw [h1, hms, h2]

end EigenvalueComparison

/-! ### 3. Non-Interacting On-Site Product Eigenvalue Counting (`\eqref{eq:cledosest1}`) -/

section NoninteractingCounting

/-- Combinatorial identity: the number of configurations `τ : ι → Fin q` differing from a fixed
ground configuration `s₀ : ι → Fin q` at `ℓ` sites is
`Nat.choose (Fintype.card ι) ℓ * (q - 1) ^ ℓ`. -/
private lemma card_configurations_with_excitations
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (s₀ : ι → Fin q) (ℓ : ℕ) :
    (Finset.univ.filter fun τ : ι → Fin q =>
      (Finset.univ.filter fun i : ι => τ i ≠ s₀ i).card = ℓ).card =
      Nat.choose (Fintype.card ι) ℓ * (q - 1) ^ ℓ := by
  let supp : (ι → Fin q) → Finset ι := fun τ => Finset.univ.filter fun i : ι => τ i ≠ s₀ i
  have hfiber : (Finset.univ.filter fun τ : ι → Fin q => (supp τ).card = ℓ) =
      ((Finset.univ : Finset ι).powersetCard ℓ).biUnion fun S =>
        Finset.univ.filter fun τ : ι → Fin q => supp τ = S := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨supp τ, h, rfl⟩, fun ⟨S, hS, hτ⟩ => hτ ▸ hS⟩
  rw [hfiber, Finset.card_biUnion]
  · have hterm : ∀ S ∈ (Finset.univ : Finset ι).powersetCard ℓ,
        (Finset.univ.filter fun τ : ι → Fin q => supp τ = S).card = (q - 1) ^ ℓ := by
      intro S hS
      have hScard : S.card = ℓ := (Finset.mem_powersetCard.mp hS).2
      let e : {τ : ι → Fin q // supp τ = S} ≃ (∀ i : S, {c : Fin q // c ≠ s₀ i.1}) :=
        { toFun := fun τ i =>
            ⟨τ.1 i.1, by
              have hi : i.1 ∈ supp τ.1 := τ.2.symm ▸ i.2
              exact (Finset.mem_filter.mp hi).2⟩
          invFun := fun f =>
            ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).1 else s₀ i, by
              ext i
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ S
              · simp [hi, (f ⟨i, hi⟩).2]
              · simp [hi]⟩
          left_inv := fun τ => by
            ext i
            by_cases hi : i ∈ S
            · simp [hi]
            · have hnot : i ∉ supp τ.1 := τ.2.symm ▸ hi
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              simp [hi, hnot]
          right_inv := fun f => by
            ext i
            simp [i.2] }
      have hcard_sub : (Finset.univ.filter fun τ : ι → Fin q => supp τ = S).card =
          Fintype.card {τ : ι → Fin q // supp τ = S} := by
        rw [Fintype.card_subtype]
      rw [hcard_sub, Fintype.card_congr e, Fintype.card_pi]
      have hfiber_card : ∀ i : S, Fintype.card {c : Fin q // c ≠ s₀ i.1} = q - 1 := by
        intro i
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      simp [hfiber_card, hScard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul]
  · intro S₁ _ S₂ _ hne
    exact Finset.disjoint_left.mpr fun τ h1 h2 => by
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)

/-- Non-interacting product Hamiltonian eigenvalue counting (`\eqref{eq:cledosest1}`): if each
single-site Hermitian matrix `h i` has unique zero ground state and on-site gap `≥ 1`, then the
number of eigenvalues of `H_{\mathrm{non}} = \sum_i h_i` in `(-∞, k)` is at most
`∑_{ℓ=0}^{k-1} \binom{|ι|}{ℓ} (q - 1)^ℓ`. -/
theorem card_eigenvalues₀_lt_noninteracting_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : 2 ≤ q)
    {h : ι → Matrix (Fin q) (Fin q) ℂ}
    (h_herm : ∀ i : ι, (h i).IsHermitian)
    (h_min : ∀ i : ι, (h_herm i).eigenvalues₀ ⟨q - 1, by simp; omega⟩ = 0)
    (h_gap : ∀ i : ι, 1 ≤ (h_herm i).eigenvalues₀ ⟨q - 2, by simp; omega⟩)
    {H : Matrix (ι → Fin q) (ι → Fin q) ℂ} (hH : H.IsHermitian)
    (hH_eq : ∀ σ τ : ι → Fin q,
      H σ τ = ∑ i : ι, if ∀ j : ι, j ≠ i → σ j = τ j then h i (σ i) (τ i) else 0)
    (k : ℕ) :
    ((Finset.univ.filter fun j : Fin (Fintype.card (ι → Fin q)) =>
      hH.eigenvalues₀ j < (k : ℝ)).card : ℝ) ≤
      ∑ ℓ ∈ Finset.range k, (Nat.choose (Fintype.card ι) ℓ : ℝ) * ((q - 1 : ℝ) ^ ℓ) := by
  let U_site : ι → Matrix (Fin q) (Fin q) ℂ := fun i => (h_herm i).eigenvectorUnitary
  let μ_site : ι → Fin q → ℝ := fun i => (h_herm i).eigenvalues
  let U_mat : Matrix (ι → Fin q) (ι → Fin q) ℂ :=
    Matrix.of fun σ τ : ι → Fin q => ∏ i : ι, U_site i (σ i) (τ i)
  have hU_unit : U_mat ∈ unitaryGroup (ι → Fin q) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, U_mat, Matrix.of_apply,
      star_prod]
    have hprod : (∑ ρ : ι → Fin q,
          (∏ i : ι, U_site i (σ i) (ρ i)) * (∏ i : ι, star (U_site i (τ i) (ρ i)))) =
        ∏ i : ι, ∑ c : Fin q, U_site i (σ i) c * star (U_site i (τ i) c) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun (i : ι) (c : Fin q) =>
        U_site i (σ i) c * star (U_site i (τ i) c)).symm
    rw [hprod]
    have hsite_orth : ∀ i : ι,
        (∑ c : Fin q, U_site i (σ i) c * star (U_site i (τ i) c)) =
          if σ i = τ i then (1 : ℂ) else 0 := by
      intro i
      have hu := congrFun (congrFun (Unitary.coe_mul_star_self (h_herm i).eigenvectorUnitary)
        (σ i)) (τ i)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U_site] using hu
    simp_rw [hsite_orth]
    by_cases hστ : σ = τ
    · subst hστ
      simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hστ)]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hστ
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  let U : unitaryGroup (ι → Fin q) ℂ := ⟨U_mat, hU_unit⟩
  let d : (ι → Fin q) → ℝ := fun τ => ∑ i : ι, μ_site i (τ i)
  let D : Matrix (ι → Fin q) (ι → Fin q) ℂ := Matrix.diagonal fun τ => ((d τ : ℝ) : ℂ)
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext σ τ
    simp only [D, Matrix.diagonal_apply]
    split_ifs <;> simp [Complex.conj_ofReal]
  have hconj : H = (U : Matrix (ι → Fin q) (ι → Fin q) ℂ) * D *
      (U : Matrix (ι → Fin q) (ι → Fin q) ℂ)ᴴ := by
    ext σ τ
    rw [hH_eq σ τ]
    simp only [U, U_mat, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.of_apply]
    have hrhs : (∑ ρ₁ : ι → Fin q, (∑ ρ₂ : ι → Fin q,
          (∏ i : ι, U_site i (σ i) (ρ₂ i)) *
            (if ρ₂ = ρ₁ then ((d ρ₂ : ℝ) : ℂ) else 0)) *
          star (∏ i : ι, U_site i (τ i) (ρ₁ i))) =
        ∑ ρ : ι → Fin q,
          ((d ρ : ℝ) : ℂ) * ∏ i : ι, (U_site i (σ i) (ρ i) * star (U_site i (τ i) (ρ i))) := by
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_eq_single ρ]
      · simp only [↓reduceIte, star_prod]
        rw [mul_right_comm, ← Finset.prod_mul_distrib, mul_comm]
      · intro ρ' _ hne; simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hrhs]
    simp only [d, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprod_split : ∀ ρ : ι → Fin q,
        ((μ_site i (ρ i) : ℝ) : ℂ) *
          ∏ j : ι, (U_site j (σ j) (ρ j) * star (U_site j (τ j) (ρ j))) =
        (U_site i (σ i) (ρ i) * ((μ_site i (ρ i) : ℝ) : ℂ) * star (U_site i (τ i) (ρ i))) *
          ∏ j ∈ Finset.univ.erase i,
            (U_site j (σ j) (ρ j) * star (U_site j (τ j) (ρ j))) := by
      intro ρ
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      ring
    simp_rw [hprod_split]
    let e_split : (ι → Fin q) ≃ Fin q × ({j : ι // j ≠ i} → Fin q) :=
      { toFun := fun ρ => (ρ i, fun j => ρ j.1)
        invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
        left_inv := fun ρ => by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun p => by
          ext
          · simp
          · rename_i j
            simp [j.2] }
    rw [← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type]
    have herase_eq : ∀ (c : Fin q) (ρ' : {j : ι // j ≠ i} → Fin q),
        (∏ j ∈ Finset.univ.erase i,
          U_site j (σ j) (e_split.symm (c, ρ') j) *
            star (U_site j (τ j) (e_split.symm (c, ρ') j))) =
        ∏ j : {j : ι // j ≠ i},
          U_site j.1 (σ j.1) (ρ' j) * star (U_site j.1 (τ j.1) (ρ' j)) := by
      intro c ρ'
      refine Finset.prod_bij (fun (j : ι) hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Subtype.mk.inj h
      · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
      · intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [e_split, hne]
    have hfst_eq : ∀ (c : Fin q) (ρ' : {j : ι // j ≠ i} → Fin q),
        e_split.symm (c, ρ') i = c := fun c ρ' => by simp [e_split]
    simp_rw [hfst_eq, herase_eq, ← Finset.mul_sum, ← Finset.sum_mul]
    have hdiag_i : (∑ c : Fin q,
          U_site i (σ i) c * ((μ_site i c : ℝ) : ℂ) * star (U_site i (τ i) c)) =
        h i (σ i) (τ i) := by
      have hspec := (h_herm i).spectral_theorem
      have hent := congrFun (congrFun hspec (σ i)) (τ i)
      simpa [U_site, μ_site, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, mul_assoc] using hent.symm
    have horth_rest : (∑ ρ' : {j : ι // j ≠ i} → Fin q,
          ∏ j : {j : ι // j ≠ i},
            U_site j.1 (σ j.1) (ρ' j) * star (U_site j.1 (τ j.1) (ρ' j))) =
        if ∀ j : ι, j ≠ i → σ j = τ j then (1 : ℂ) else 0 := by
      rw [← Fintype.prod_sum fun (j : {j : ι // j ≠ i}) (c : Fin q) =>
        U_site j.1 (σ j.1) c * star (U_site j.1 (τ j.1) c)]
      have hfac : ∀ j : {j : ι // j ≠ i},
          (∑ c : Fin q, U_site j.1 (σ j.1) c * star (U_site j.1 (τ j.1) c)) =
            if σ j.1 = τ j.1 then (1 : ℂ) else 0 := by
        intro j
        have hu := congrFun (congrFun (Unitary.coe_mul_star_self (h_herm j.1).eigenvectorUnitary)
          (σ j.1)) (τ j.1)
        simpa [U_site, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      simp_rw [hfac]
      by_cases hall : ∀ j : ι, j ≠ i → σ j = τ j
      · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
        exact Finset.prod_eq_one fun j _ => by simp [hall j.1 j.2]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
        push Not at hall
        obtain ⟨j₀, hj₀, hne₀⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨j₀, hj₀⟩) (by simp [hne₀])
    rw [hdiag_i, horth_rest]
    split_ifs <;> ring
  have heig_congr : ∀ j : Fin (Fintype.card (ι → Fin q)),
      hH.eigenvalues₀ j = hD_herm.eigenvalues₀ j := by
    intro j
    have hUDU : ((U : Matrix (ι → Fin q) (ι → Fin q) ℂ) * D *
        (U : Matrix (ι → Fin q) (ι → Fin q) ℂ)ᴴ).IsHermitian := hconj ▸ hH
    have heq1 : hH.eigenvalues₀ j = hUDU.eigenvalues₀ j := by
      simp only [Matrix.IsHermitian.eigenvalues₀, hconj]
    rw [heq1, eigenvalues₀_unitary_conj U hD_herm hUDU j]
  have hcard_eq : (Finset.univ.filter fun j : Fin (Fintype.card (ι → Fin q)) =>
        hH.eigenvalues₀ j < (k : ℝ)).card =
      (Finset.univ.filter fun τ : ι → Fin q => d τ < (k : ℝ)).card := by
    simp_rw [heig_congr]
    exact card_eigenvalues₀_diagonal_eq d hD_herm (fun x => x < (k : ℝ))
  let eq_q : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  let s₀ : ι → Fin q := fun _ => eq_q ⟨q - 1, by simp; omega⟩
  have hμ_zero : ∀ i : ι, μ_site i (s₀ i) = 0 := by
    intro i
    dsimp [μ_site, s₀, eq_q]
    rw [(h_herm i).eigenvalues_apply_equivOfCardEq]
    exact h_min i
  have hμ_ge1 : ∀ (i : ι) (c : Fin q), c ≠ s₀ i → 1 ≤ μ_site i c := by
    intro i c hc
    let idx : Fin (Fintype.card (Fin q)) := eq_q.symm c
    have hidx_ne : idx ≠ ⟨q - 1, by simp; omega⟩ := by
      intro heq
      apply hc
      calc c = eq_q (eq_q.symm c) := (eq_q.apply_symm_apply c).symm
        _ = eq_q idx := rfl
        _ = s₀ i := by rw [heq]
    have hidx_le : (idx : ℕ) ≤ q - 2 := by
      have hlt : (idx : ℕ) < q := by simpa using idx.isLt
      have hne : (idx : ℕ) ≠ q - 1 := fun h => hidx_ne (Fin.ext h)
      omega
    have hanti : (h_herm i).eigenvalues₀ ⟨q - 2, by simp; omega⟩ ≤
        (h_herm i).eigenvalues₀ idx :=
      (h_herm i).eigenvalues₀_antitone hidx_le
    have hval : μ_site i c = (h_herm i).eigenvalues₀ idx := rfl
    linarith [h_gap i]
  have hexc_le_d : ∀ τ : ι → Fin q,
      (((Finset.univ.filter fun i : ι => τ i ≠ s₀ i).card : ℕ) : ℝ) ≤ d τ := by
    intro τ
    dsimp [d]
    have h1 : (((Finset.univ.filter fun i : ι => τ i ≠ s₀ i).card : ℕ) : ℝ) =
        ∑ i : ι, if τ i ≠ s₀ i then (1 : ℝ) else 0 := by
      simp [Finset.sum_ite]
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hci : τ i = s₀ i
    · simp [hci, hμ_zero i]
    · simp [hci, hμ_ge1 i (τ i) hci]
  have hsub : (Finset.univ.filter fun τ : ι → Fin q => d τ < (k : ℝ)) ⊆
      (Finset.range k).biUnion fun ℓ =>
        Finset.univ.filter fun τ : ι → Fin q =>
          (Finset.univ.filter fun i : ι => τ i ≠ s₀ i).card = ℓ := by
    intro τ hτ
    rw [Finset.mem_filter] at hτ
    rw [Finset.mem_biUnion]
    have hlt_nat : (Finset.univ.filter fun i : ι => τ i ≠ s₀ i).card < k := by
      exact_mod_cast (hexc_le_d τ).trans_lt hτ.2
    exact ⟨_, Finset.mem_range.mpr hlt_nat,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard_bound : (Finset.univ.filter fun τ : ι → Fin q => d τ < (k : ℝ)).card ≤
      ∑ ℓ ∈ Finset.range k, Nat.choose (Fintype.card ι) ℓ * ((q - 1 : ℕ) ^ ℓ) := by
    calc (Finset.univ.filter fun τ : ι → Fin q => d τ < (k : ℝ)).card
        ≤ ((Finset.range k).biUnion fun ℓ =>
            Finset.univ.filter fun τ : ι → Fin q =>
              (Finset.univ.filter fun i : ι => τ i ≠ s₀ i).card = ℓ).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ ℓ ∈ Finset.range k,
            (Finset.univ.filter fun τ : ι → Fin q =>
              (Finset.univ.filter fun i : ι => τ i ≠ s₀ i).card = ℓ).card :=
          Finset.card_biUnion_le
      _ = ∑ ℓ ∈ Finset.range k, Nat.choose (Fintype.card ι) ℓ * ((q - 1 : ℕ) ^ ℓ) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          exact card_configurations_with_excitations s₀ ℓ
  have hcast_eq : (∑ ℓ ∈ Finset.range k,
        (Nat.choose (Fintype.card ι) ℓ : ℝ) * ((q - 1 : ℝ) ^ ℓ)) =
      ((∑ ℓ ∈ Finset.range k, Nat.choose (Fintype.card ι) ℓ * ((q - 1 : ℕ) ^ ℓ) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
    rfl
  rw [hcard_eq, hcast_eq]
  exact Nat.cast_le.mpr hcard_bound

/-- Elementary binomial-exponential bound (`\eqref{eq:cledosest1}`):
`∑_{ℓ=0}^{k-1} \binom{n}{ℓ} (q - 1)^ℓ ≤ 1 + \mathbf{1}_{k \ge 2} e^{q-1} n^k`. -/
theorem sum_choose_mul_pow_le_one_add_exp (n q k : ℕ) (hq : 2 ≤ q) :
    (∑ ℓ ∈ Finset.range k, (Nat.choose n ℓ : ℝ) * ((q - 1 : ℝ) ^ ℓ)) ≤
      1 + (if 2 ≤ k then Real.exp (q - 1) * (n : ℝ) ^ k else 0) := by
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
    linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  rcases eq_or_ne k 1 with rfl | hkne1
  · simp
  have hk2 : 2 ≤ k := by omega
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hk2 h), hk_eq, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  have htail : (∑ ℓ ∈ Finset.range (k - 1),
        (Nat.choose n (ℓ + 1) : ℝ) * ((q - 1 : ℝ) ^ (ℓ + 1))) ≤
      Real.exp (q - 1) * (n : ℝ) ^ k := by
    have hterm : ∀ ℓ ∈ Finset.range (k - 1),
        (Nat.choose n (ℓ + 1) : ℝ) * ((q - 1 : ℝ) ^ (ℓ + 1)) ≤
          (((q - 1 : ℝ) ^ (ℓ + 1)) / (((ℓ + 1).factorial : ℕ) : ℝ)) * (n : ℝ) ^ k := by
      intro ℓ hℓ
      have hℓ_lt : ℓ + 1 < k := by
        rw [Finset.mem_range] at hℓ
        omega
      have hchoose_le : (Nat.choose n (ℓ + 1) : ℝ) ≤
          ((n : ℝ) ^ (ℓ + 1)) / (((ℓ + 1).factorial : ℕ) : ℝ) := by
        have hnat : Nat.choose n (ℓ + 1) * (ℓ + 1).factorial ≤ n ^ (ℓ + 1) := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow n (ℓ + 1)
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        exact_mod_cast hnat
      have hpow_le : (n : ℝ) ^ (ℓ + 1) ≤ (n : ℝ) ^ k := by
        rcases Nat.eq_zero_or_pos n with rfl | hn1
        · simp [Nat.ne_of_gt hk1]
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hn1) hℓ_lt.le
      calc (Nat.choose n (ℓ + 1) : ℝ) * ((q - 1 : ℝ) ^ (ℓ + 1))
          ≤ (((n : ℝ) ^ (ℓ + 1)) / (((ℓ + 1).factorial : ℕ) : ℝ)) *
              ((q - 1 : ℝ) ^ (ℓ + 1)) :=
            mul_le_mul_of_nonneg_right hchoose_le (by positivity)
        _ = (((q - 1 : ℝ) ^ (ℓ + 1)) / (((ℓ + 1).factorial : ℕ) : ℝ)) *
              (n : ℝ) ^ (ℓ + 1) := by ring
        _ ≤ (((q - 1 : ℝ) ^ (ℓ + 1)) / (((ℓ + 1).factorial : ℕ) : ℝ)) *
              (n : ℝ) ^ k := by gcongr
    have hexp_tail : (∑ ℓ ∈ Finset.range (k - 1),
          ((q - 1 : ℝ) ^ (ℓ + 1)) / (((ℓ + 1).factorial : ℕ) : ℝ)) ≤
        Real.exp (q - 1) := by
      have hsum_k : 1 + (∑ ℓ ∈ Finset.range (k - 1),
            ((q - 1 : ℝ) ^ (ℓ + 1)) / (((ℓ + 1).factorial : ℕ) : ℝ)) =
          ∑ m ∈ Finset.range k, ((q - 1 : ℝ) ^ m) / ((m.factorial : ℕ) : ℝ) := by
        conv_rhs => rw [hk_eq, Finset.sum_range_succ']
        simp [add_comm]
      have hle_exp := Real.sum_le_exp_of_nonneg hq_nonneg k
      linarith
    calc ∑ ℓ ∈ Finset.range (k - 1),
          (Nat.choose n (ℓ + 1) : ℝ) * ((q - 1 : ℝ) ^ (ℓ + 1))
        ≤ ∑ ℓ ∈ Finset.range (k - 1),
            (((q - 1 : ℝ) ^ (ℓ + 1)) / (((ℓ + 1).factorial : ℕ) : ℝ)) * (n : ℝ) ^ k :=
          Finset.sum_le_sum hterm
      _ = (∑ ℓ ∈ Finset.range (k - 1),
            ((q - 1 : ℝ) ^ (ℓ + 1)) / (((ℓ + 1).factorial : ℕ) : ℝ)) * (n : ℝ) ^ k := by
          rw [← Finset.sum_mul]
      _ ≤ Real.exp (q - 1) * (n : ℝ) ^ k := by gcongr
  rw [← hk_eq]
  linarith

/-- Ground-state eigenvalue `0` and spectral gap `≥ 1` for a non-interacting product Hamiltonian
`H = ∑_{i : ι} h_i` on `ι → Fin q` (`[Nonempty ι]`, `2 ≤ q`) when each `h_i ≥ 0` has ground-state
eigenvalue `0` and gap `≥ 1`. -/
theorem noninteracting_ground_and_gap {q : ℕ} (hq : 2 ≤ q)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {h : ι → Matrix (Fin q) (Fin q) ℂ}
    (hh_psd : ∀ i : ι, (h i).PosSemidef)
    (hh_min : ∀ i : ι, (hh_psd i).isHermitian.eigenvalues₀ ⟨q - 1, by simp; omega⟩ = 0)
    (hh_gap : ∀ i : ι, 1 ≤ (hh_psd i).isHermitian.eigenvalues₀ ⟨q - 2, by simp; omega⟩)
    {H : Matrix (ι → Fin q) (ι → Fin q) ℂ} (hH : H.IsHermitian)
    (hH_apply : ∀ σ τ : ι → Fin q,
      H σ τ = ∑ i : ι, if ∀ j : ι, j ≠ i → σ j = τ j then h i (σ i) (τ i) else 0) :
    have hN : 2 ≤ Fintype.card (ι → Fin q) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      calc 2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ Fintype.card ι := Nat.pow_le_pow_right (by omega) Fintype.card_pos
    hH.eigenvalues₀ ⟨Fintype.card (ι → Fin q) - 1, by omega⟩ = 0 ∧
    1 ≤ hH.eigenvalues₀ ⟨Fintype.card (ι → Fin q) - 2, by omega⟩ := by
  intro hN
  let N : ℕ := Fintype.card (ι → Fin q)
  have hmin0 : hH.eigenvalues₀ ⟨N - 1, by omega⟩ = 0 := by
    have hnonneg : 0 ≤ hH.eigenvalues₀ ⟨N - 1, by omega⟩ := by
      have hH_psd : H.PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun ψ => ?_
        rw [Complex.nonneg_iff]
        have hdecomp : star ψ ⬝ᵥ (H *ᵥ ψ) =
            ∑ i : ι, ∑ ρ' : {j : ι // j ≠ i} → Fin q,
              let e_split : (ι → Fin q) ≃ Fin q × ({j : ι // j ≠ i} → Fin q) :=
                { toFun := fun ρ => (ρ i, fun j => ρ j.1)
                  invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
                  left_inv := fun ρ => by
                    ext j; by_cases hj : j = i
                    · subst hj; simp
                    · simp [hj]
                  right_inv := fun p => by
                    ext
                    · simp
                    · rename_i j; simp [j.2] }
              let v : Fin q → ℂ := fun c => ψ (e_split.symm (c, ρ'))
              star v ⬝ᵥ (h i *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hH_apply]
          simp_rw [Finset.sum_mul]
          conv_lhs =>
            arg 2; ext σ
            rw [Finset.mul_sum]
            arg 2; ext τ
            rw [Finset.mul_sum]
          conv_lhs =>
            arg 2; ext σ
            rw [Finset.sum_comm]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun (σ : ι → Fin q) (i : ι) =>
              ∑ τ : ι → Fin q, star (ψ σ) *
                ((if ∀ j : ι, j ≠ i → σ j = τ j then h i (σ i) (τ i) else 0) * ψ τ))]
          refine Finset.sum_congr rfl fun i _ => ?_
          let e_split : (ι → Fin q) ≃ Fin q × ({j : ι // j ≠ i} → Fin q) :=
            { toFun := fun ρ => (ρ i, fun j => ρ j.1)
              invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
              left_inv := fun ρ => by
                ext j; by_cases hj : j = i
                · subst hj; simp
                · simp [hj]
              right_inv := fun p => by
                ext
                · simp
                · rename_i j; simp [j.2] }
          rw [← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ' _ => ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single (s := Finset.univ) ρ']
          · conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            have hall : ∀ j : ι, j ≠ i → e_split.symm (c, ρ') j = e_split.symm (d, ρ') j := by
              intro j hj; simp [e_split, hj]
            rw [ite_eq_left_iff.mpr (fun hnot => absurd hall hnot)]
            dsimp [e_split]
            simp only [↓reduceDIte]
          · intro ρ'' _ hne
            refine Finset.sum_eq_zero fun d _ => ?_
            have hnot : ¬ ∀ j : ι, j ≠ i → e_split.symm (c, ρ') j = e_split.symm (d, ρ'') j := by
              intro hall
              apply hne
              ext j
              have hj := hall j.1 j.2
              have hj' : ρ' j = ρ'' j := by simpa [e_split, j.2] using hj
              exact congrArg Fin.val hj'.symm
            rw [ite_eq_right_iff.mpr (fun hyes => absurd hyes hnot), zero_mul, mul_zero]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        rw [hdecomp]
        refine ⟨?_, ?_⟩
        · rw [Complex.re_sum]
          refine Finset.sum_nonneg fun i _ => ?_
          rw [Complex.re_sum]
          exact Finset.sum_nonneg fun ρ' _ => ((hh_psd i).dotProduct_mulVec_nonneg _).1
        · rw [Complex.im_sum]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Complex.im_sum]
          exact Finset.sum_eq_zero fun ρ' _ => ((hh_psd i).dotProduct_mulVec_nonneg _).2.symm
      exact hH_psd.eigenvalues₀_nonneg _
    have hle0 : hH.eigenvalues₀ ⟨N - 1, by omega⟩ ≤ 0 := by
      let eq_q : Fin (Fintype.card (Fin q)) ≃ Fin q :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
      let c₀ : Fin q := eq_q ⟨q - 1, by simp; omega⟩
      let u : ι → Fin q → ℂ := fun i a =>
        ((hh_psd i).isHermitian.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) a c₀
      have hu_norm : ∀ i : ι, ∑ a : Fin q, star (u i a) * u i a = 1 := by
        intro i
        have hu := congrFun (congrFun
          (Unitary.coe_star_mul_self (hh_psd i).isHermitian.eigenvectorUnitary) c₀) c₀
        simpa [u, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      have hu_ker : ∀ i : ι, h i *ᵥ u i = 0 := by
        intro i
        ext a
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hspec := (hh_psd i).isHermitian.spectral_theorem
        have hrewrite : (∑ b : Fin q, h i a b * u i b) =
            ∑ k : Fin q,
              ((hh_psd i).isHermitian.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) a k *
                (((hh_psd i).isHermitian.eigenvalues k : ℝ) : ℂ) *
                ∑ b : Fin q,
                  star (((hh_psd i).isHermitian.eigenvectorUnitary :
                    Matrix (Fin q) (Fin q) ℂ) b k) * u i b := by
          conv_lhs =>
            arg 2; ext b
            rw [congrFun (congrFun hspec a) b]
          simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
          ring
        rw [hrewrite]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = c₀
        · subst hk
          have heig0 : (hh_psd i).isHermitian.eigenvalues c₀ = 0 := by
            dsimp [c₀, eq_q]
            rw [(hh_psd i).isHermitian.eigenvalues_apply_equivOfCardEq]
            exact hh_min i
          simp [heig0]
        · have horth := congrFun (congrFun
            (Unitary.coe_star_mul_self (hh_psd i).isHermitian.eigenvectorUnitary) k) c₀
          simp only [Matrix.mul_apply, Matrix.one_apply, hk, ↓reduceIte] at horth
          have hzero : (∑ b : Fin q,
              star (((hh_psd i).isHermitian.eigenvectorUnitary :
                Matrix (Fin q) (Fin q) ℂ) b k) * u i b) = 0 := horth
          rw [hzero, mul_zero]
      let ψ₀ : (ι → Fin q) → ℂ := fun σ => ∏ i : ι, u i (σ i)
      have hψ_norm : (star ψ₀ ⬝ᵥ ψ₀).re = 1 := by
        have hsum1 : star ψ₀ ⬝ᵥ ψ₀ = 1 := by
          simp only [dotProduct, Pi.star_apply, ψ₀, star_prod, ← Finset.prod_mul_distrib]
          rw [← Fintype.prod_sum fun i a => star (u i a) * u i a]
          exact Finset.prod_eq_one fun i _ => hu_norm i
        rw [hsum1, Complex.one_re]
      have hHψ : H *ᵥ ψ₀ = 0 := by
        ext σ
        simp only [Matrix.mulVec, dotProduct, hH_apply, Finset.sum_mul, Pi.zero_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        let e_split : (ι → Fin q) ≃ Fin q × ({j : ι // j ≠ i} → Fin q) :=
          { toFun := fun ρ => (ρ i, fun j => ρ j.1)
            invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
            left_inv := fun ρ => by
              ext j; by_cases hj : j = i
              · subst hj; simp
              · simp [hj]
            right_inv := fun p => by
              ext
              · simp
              · rename_i j; simp [j.2] }
        rw [← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type, Finset.sum_comm]
        let ρ₀ : {j : ι // j ≠ i} → Fin q := fun j => σ j.1
        rw [Finset.sum_eq_single ρ₀]
        · have hterm : (∑ c : Fin q,
              (if ∀ j : ι, j ≠ i → σ j = e_split.symm (c, ρ₀) j then
                h i (σ i) (e_split.symm (c, ρ₀) i)
              else 0) * ψ₀ (e_split.symm (c, ρ₀))) =
              (∏ j ∈ Finset.univ.erase i, u j (σ j)) * (h i *ᵥ u i) (σ i) := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hall : ∀ j : ι, j ≠ i → σ j = e_split.symm (c, ρ₀) j := by
              intro j hj; simp [e_split, hj, ρ₀]
            rw [ite_eq_left_iff.mpr (fun hnot => absurd hall hnot)]
            dsimp [ψ₀]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            have herase : (∏ j ∈ Finset.univ.erase i, u j (e_split.symm (c, ρ₀) j)) =
                ∏ j ∈ Finset.univ.erase i, u j (σ j) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have hne := (Finset.mem_erase.mp hj).1
              simp [e_split, hne, ρ₀]
            have hfst_c : e_split.symm (c, ρ₀) i = c := by simp [e_split]
            rw [herase, hfst_c]
            ring
          rw [hterm, hu_ker i, Pi.zero_apply, mul_zero]
        · intro ρ' _ hne
          refine Finset.sum_eq_zero fun c _ => ?_
          have hnot : ¬ ∀ j : ι, j ≠ i → σ j = e_split.symm (c, ρ') j := by
            intro hall
            apply hne
            ext j
            have hj := hall j.1 j.2
            dsimp [e_split, ρ₀] at hj
            split_ifs at hj with h
            · exact absurd h j.2
            · exact congrArg Fin.val hj.symm
          rw [ite_eq_right_iff.mpr (fun hyes => absurd hyes hnot), zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      let U : Matrix (ι → Fin q) (ι → Fin q) ℂ := hH.eigenvectorUnitary
      let w : (ι → Fin q) → ℂ := Uᴴ *ᵥ ψ₀
      have hUw : U *ᵥ w = ψ₀ := by
        dsimp [w]
        rw [Matrix.mulVec_mulVec]
        have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
        rw [hUU, Matrix.one_mulVec]
      have hw_norm : (star w ⬝ᵥ w).re = 1 := by
        have hw_eq : star w ⬝ᵥ w = star ψ₀ ⬝ᵥ ψ₀ := by
          calc star w ⬝ᵥ w = star (Uᴴ *ᵥ ψ₀) ⬝ᵥ w := rfl
            _ = (star ψ₀ ᵥ* U) ⬝ᵥ w := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
            _ = star ψ₀ ⬝ᵥ (U *ᵥ w) := (Matrix.dotProduct_mulVec (star ψ₀) U w).symm
            _ = star ψ₀ ⬝ᵥ ψ₀ := by rw [hUw]
        rw [hw_eq, hψ_norm]
      have hquad0 : (star ψ₀ ⬝ᵥ (H *ᵥ ψ₀)).re = 0 := by
        rw [hHψ, dotProduct_zero, Complex.zero_re]
      have hspec_quad : (star ψ₀ ⬝ᵥ (H *ᵥ ψ₀)).re =
          ∑ k : ι → Fin q, hH.eigenvalues k * (star (w k) * w k).re := by
        have h1 : star ψ₀ ⬝ᵥ (H *ᵥ ψ₀) =
            ∑ k : ι → Fin q, ((hH.eigenvalues k : ℝ) : ℂ) * (star (w k) * w k) := by
          conv_lhs => rw [← hUw, hH.spectral_theorem]
          simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
          have hstep1 : star (U *ᵥ w) ⬝ᵥ
              ((U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) *ᵥ (U *ᵥ w)) =
              star w ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star w) Uᴴ]
            congr 1
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
              Matrix.mul_assoc, hUU, Matrix.mul_one]
          rw [hstep1]
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Function.comp_apply,
            RCLike.ofReal_eq_complex_ofReal]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp
      have hlb : hH.eigenvalues₀ ⟨N - 1, by omega⟩ ≤
          ∑ k : ι → Fin q, hH.eigenvalues k * (star (w k) * w k).re := by
        have hmul_lb : hH.eigenvalues₀ ⟨N - 1, by omega⟩ * (star w ⬝ᵥ w).re ≤
            ∑ k : ι → Fin q, hH.eigenvalues k * (star (w k) * w k).re := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have hre_nonneg : 0 ≤ (star (w k) * w k).re := by
            simpa [Complex.normSq_apply] using Complex.normSq_nonneg (w k)
          have heig_ge : hH.eigenvalues₀ ⟨N - 1, by omega⟩ ≤ hH.eigenvalues k := by
            let eq_N := Fintype.equivOfCardEq (Fintype.card_fin N)
            have hk_eq : hH.eigenvalues k = hH.eigenvalues₀ (eq_N.symm k) := by
              simpa [eq_N] using hH.eigenvalues_apply_equivOfCardEq (eq_N.symm k)
            rw [hk_eq]
            exact hH.eigenvalues₀_antitone (by
              have hlt := (eq_N.symm k).isLt
              simp only [Fin.le_def]; omega)
          exact mul_le_mul_of_nonneg_right heig_ge hre_nonneg
        rwa [hw_norm, mul_one] at hmul_lb
      linarith [hquad0, hspec_quad, hlb]
    linarith
  refine ⟨hmin0, ?_⟩
  by_contra hlt1
  push Not at hlt1
  have hcard1 := card_eigenvalues₀_lt_noninteracting_le hq
    (fun i => (hh_psd i).isHermitian) hh_min hh_gap hH hH_apply 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, mul_one] at hcard1
  let j₀ : Fin N := ⟨N - 1, by omega⟩
  let j₁ : Fin N := ⟨N - 2, by omega⟩
  have hsub : ({j₀, j₁} : Finset (Fin N)) ⊆
      Finset.univ.filter fun j : Fin N => hH.eigenvalues₀ j < (1 : ℝ) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl
    · linarith [hmin0]
    · exact hlt1
  have hpair : ({j₀, j₁} : Finset (Fin N)).card = 2 := by
    refine Finset.card_pair ?_
    intro heq
    have : (N - 1 : ℕ) = N - 2 := congrArg Fin.val heq
    omega
  have hle2 : (2 : ℝ) ≤ 1 := by
    have hc : (2 : ℕ) ≤ (Finset.univ.filter fun j : Fin N => hH.eigenvalues₀ j < (1 : ℝ)).card := by
      rw [← hpair]
      exact Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hc).trans hcard1
  linarith

/-- Polynomial-vs-exponential bound `(1 + x)^m ≤ (m! / α^m) exp(α) exp(α x)` for `x ≥ 0` and
`α > 0`. -/
theorem one_add_pow_le_mul_exp {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) (m : ℕ) :
    (1 + x) ^ m ≤ ((m.factorial : ℝ) / α ^ m) * Real.exp α * Real.exp (α * x) := by
  have hy : 0 ≤ α * (1 + x) := by positivity
  have hexp := Real.pow_div_factorial_le_exp (α * (1 + x)) hy m
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hexp
  have hexp_split : Real.exp (α * (1 + x)) = Real.exp α * Real.exp (α * x) := by
    rw [mul_add, mul_one, Real.exp_add]
  rw [mul_pow, hexp_split] at hexp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα m)]
  linarith

/-- Geometric-series constant `c_m ≥ 2` depending only on `m : ℕ` bounding
`∑_{k=1}^{K} (1 + k^m) q^k ≤ c_m q` for `0 ≤ q ≤ 1 / 2`. -/
def cledosGeomConst (m : ℕ) : ℝ :=
  2 + 2 * ((m.factorial : ℝ) / ((Real.log 2 / 2) ^ m)) *
    ((Real.sqrt 2 / 2) / (1 - Real.sqrt 2 / 2))

theorem cledosGeomConst_def (m : ℕ) :
    cledosGeomConst m =
      2 + 2 * ((m.factorial : ℝ) / ((Real.log 2 / 2) ^ m)) *
        ((Real.sqrt 2 / 2) / (1 - Real.sqrt 2 / 2)) := rfl

theorem two_le_cledosGeomConst (m : ℕ) : 2 ≤ cledosGeomConst m := by
  have hlog : 0 < Real.log 2 / 2 := half_pos (Real.log_pos (by norm_num))
  have hsqrt_pos : 0 < Real.sqrt 2 / 2 := half_pos (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt_lt : Real.sqrt 2 / 2 < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hnonneg : 0 ≤ 2 * ((m.factorial : ℝ) / ((Real.log 2 / 2) ^ m)) *
      ((Real.sqrt 2 / 2) / (1 - Real.sqrt 2 / 2)) := by
    positivity
  rw [cledosGeomConst_def]
  linarith

/-- Finite polynomial-geometric sum bound `∑_{k=1}^{K} (1 + k^m) q^k ≤ cledosGeomConst m * q`
for `0 ≤ q ≤ 1 / 2`. -/
theorem sum_Icc_one_add_pow_mul_pow_le {m K : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    (∑ k ∈ Finset.Icc 1 K, (1 + (k : ℝ) ^ m) * q ^ k) ≤ cledosGeomConst m * q := by
  let α : ℝ := Real.log 2 / 2
  have hα : 0 < α := half_pos (Real.log_pos (by norm_num))
  let r : ℝ := Real.sqrt 2 / 2
  have hr0 : 0 < r := half_pos (Real.sqrt_pos.mpr (by norm_num))
  have hr1 : r < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [r]
    linarith
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      (1 + (k : ℝ) ^ m) * q ^ k ≤
        (2 * (1 / 2 : ℝ) ^ k + 2 * ((m.factorial : ℝ) / (α ^ m)) * r ^ k) * q := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hqk : q ^ k ≤ 2 * (1 / 2 : ℝ) ^ k * q := by
      have hpow : q ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ hq0 hq1 (k - 1)
      have hsplit_q : q ^ k = q ^ (k - 1) * q := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      have hsplit_half : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
        have h2 : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        linarith
      rw [hsplit_q]
      calc q ^ (k - 1) * q ≤ (1 / 2 : ℝ) ^ (k - 1) * q :=
            mul_le_mul_of_nonneg_right hpow hq0
        _ = 2 * (1 / 2 : ℝ) ^ k * q := by rw [hsplit_half]
    have hkm : (k : ℝ) ^ m ≤ ((m.factorial : ℝ) / (α ^ m)) * (Real.sqrt 2) ^ k := by
      have hx : 0 ≤ (k : ℝ) * α := by positivity
      have hexp := Real.pow_div_factorial_le_exp ((k : ℝ) * α) hx m
      have hmul : ((k : ℝ) * α) ^ m ≤ (m.factorial : ℝ) * Real.exp ((k : ℝ) * α) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hexp
        linarith
      have hexp_sqrt : Real.exp ((k : ℝ) * α) = (Real.sqrt 2) ^ k := by
        have hbase : Real.exp α = Real.sqrt 2 := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
        rw [Real.exp_nat_mul, hbase]
      rw [mul_pow, hexp_sqrt] at hmul
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα m)]
      linarith
    have hprod : (k : ℝ) ^ m * (1 / 2 : ℝ) ^ k ≤ ((m.factorial : ℝ) / (α ^ m)) * r ^ k := by
      calc (k : ℝ) ^ m * (1 / 2 : ℝ) ^ k
          ≤ (((m.factorial : ℝ) / (α ^ m)) * (Real.sqrt 2) ^ k) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hkm (by positivity)
        _ = ((m.factorial : ℝ) / (α ^ m)) * ((Real.sqrt 2 * (1 / 2 : ℝ)) ^ k) := by
            rw [mul_pow]; ring
        _ = ((m.factorial : ℝ) / (α ^ m)) * r ^ k := by
            congr 2; simp [r, div_eq_mul_inv]
    calc (1 + (k : ℝ) ^ m) * q ^ k
        ≤ (1 + (k : ℝ) ^ m) * (2 * (1 / 2 : ℝ) ^ k * q) :=
          mul_le_mul_of_nonneg_left hqk (by positivity)
      _ = (2 * (1 / 2 : ℝ) ^ k + 2 * ((k : ℝ) ^ m * (1 / 2 : ℝ) ^ k)) * q := by ring
      _ ≤ (2 * (1 / 2 : ℝ) ^ k + 2 * (((m.factorial : ℝ) / (α ^ m)) * r ^ k)) * q := by
          gcongr
      _ = (2 * (1 / 2 : ℝ) ^ k + 2 * ((m.factorial : ℝ) / (α ^ m)) * r ^ k) * q := by ring
  have hsum_half : (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k) ≤ 1 := by
    have hrange : (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k) + 1 =
        ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k := by
      rw [Finset.sum_range_succ', pow_zero]
      congr 1
      refine (Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ h
        omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rfl
    have hgeom : (∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (K + 1) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (K + 1) := by ring
      linarith
    linarith
  have hsum_r : (∑ k ∈ Finset.Icc 1 K, r ^ k) ≤ r / (1 - r) := by
    have hrange : (∑ k ∈ Finset.Icc 1 K, r ^ k) + 1 =
        ∑ k ∈ Finset.range (K + 1), r ^ k := by
      rw [Finset.sum_range_succ', pow_zero]
      congr 1
      refine (Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ h
        omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rfl
    have hgeom : (∑ k ∈ Finset.range (K + 1), r ^ k) ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne]
      have hnonneg : 0 ≤ r ^ (K + 1) := by positivity
      have hpos : 0 < 1 - r := by linarith
      have hrew : (r ^ (K + 1) - 1) / (r - 1) = (1 - r ^ (K + 1)) / (1 - r) := by
        have hne : 1 - r ≠ 0 := by linarith
        have hne' : r - 1 ≠ 0 := by linarith
        field_simp [hne, hne']
        ring
      rw [hrew, div_le_div_iff_of_pos_right hpos]
      linarith
    have h1 : 1 / (1 - r) - 1 = r / (1 - r) := by
      have hne : 1 - r ≠ 0 := by linarith
      field_simp [hne]
      ring
    linarith
  calc ∑ k ∈ Finset.Icc 1 K, (1 + (k : ℝ) ^ m) * q ^ k
      ≤ ∑ k ∈ Finset.Icc 1 K,
          (2 * (1 / 2 : ℝ) ^ k + 2 * ((m.factorial : ℝ) / (α ^ m)) * r ^ k) * q :=
        Finset.sum_le_sum hterm
    _ = (2 * (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k) +
          2 * ((m.factorial : ℝ) / (α ^ m)) * (∑ k ∈ Finset.Icc 1 K, r ^ k)) * q := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * 1 + 2 * ((m.factorial : ℝ) / (α ^ m)) * (r / (1 - r))) * q := by
        gcongr
    _ = cledosGeomConst m * q := by
        rw [cledosGeomConst_def]
        ring

private lemma trace_eq_of_finset_eq {Λ S : Type*} [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S)
    {X Λ₁ Λ₂ : Finset Λ} (h : Λ₁ = Λ₂)
    (h₁ : X ⊆ Λ₁) (h₂ : X ⊆ Λ₂) (A : LocalAlg S X) (β : ℝ) :
    (gibbsDensityMatrix (Φ.localHamiltonian Λ₁) β * localEmbed h₁ A).trace =
      (gibbsDensityMatrix (Φ.localHamiltonian Λ₂) β * localEmbed h₂ A).trace ∧
    (groundStateProj (Φ.isHermitian_localHamiltonian Λ₁) * localEmbed h₁ A).trace =
      (groundStateProj (Φ.isHermitian_localHamiltonian Λ₂) * localEmbed h₂ A).trace := by
  subst h
  exact ⟨rfl, rfl⟩

/-- Explicit `(CLEDOS) + (LI) → (CONV)` bound with `Λ`-independent constant
`C_m = cledosGeomConst m` (cf. `niceCONV_of_CLEDOS`, Proposition 4.1(i)). -/
theorem cledos_explicit_conv_bound {Λ S : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : SimpleGraph Λ) (hG : G.Connected)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S)
    {D m : ℕ} {Cvol R₀ δ : ℝ} {fLI zeLI : ℝ → ℝ}
    (hvol : IsVolumeGrowthGraph G D Cvol)
    (hCvol : 0 ≤ Cvol) (hR₀ : 0 < R₀)
    (hS : 2 ≤ Fintype.card S)
    (hLI : HasUniformLocalIndistinguishability G Φ R₀ 0 fLI zeLI)
    (hcledos : HasControlledLowEnergyDOS G Φ R₀ δ m)
    {X : Finset Λ} (hXsub : X ⊆ Finset.univ) (hXconn : IsConnectedSubgraph G X)
    (A : LocalAlg S X) {β : ℝ} (hβ_pos : 0 < β) {r : ℝ} (hr : R₀ < r) :
    let C_m : ℝ := cledosGeomConst m
    ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β * localEmbed hXsub A).trace -
      (groundStateProj (Φ.isHermitian_localHamiltonian Finset.univ) *
        localEmbed hXsub A).trace‖ ≤
    2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
      (zeLI r + C_m * (1 + (1 + Cvol * r ^ D) ^ m) * Real.exp (-δ * β))) := by
  intro C_m
  obtain ⟨hfLI_nonneg, hfLI_mono, hzeLI_anti, hzeLI_tend, _, hLI_all⟩ := hLI
  obtain ⟨hδ, hm, hcledos_loc⟩ := hcledos
  have hCm_ge_geom : cledosGeomConst m ≤ C_m := le_rfl
  have hCm_ge2 : 2 ≤ C_m := (two_le_cledosGeomConst m).trans hCm_ge_geom
  have hCm_pos : 0 < C_m := by linarith
  have hsub_gap : ∀ (Λ' : Finset Λ), IsConnectedSubgraph G Λ' →
      (∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ') →
      2 ≤ Fintype.card (↥Λ' → S) ∧
      ∀ (hN : 2 ≤ Fintype.card (↥Λ' → S)),
        δ ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
              ⟨Fintype.card (↥Λ' → S) - 2, by omega⟩ -
            (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
              ⟨Fintype.card (↥Λ' → S) - 1, by omega⟩ := by
    intro Λ' hΛ'conn hΛ'ball
    rcases hΛ'ball with ⟨x₀, hx₀, hx₀_ball⟩
    have hΛ'_pos : 1 ≤ Λ'.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
    have hN' : 2 ≤ Fintype.card (↥Λ' → S) := by
      rw [Fintype.card_fun, Fintype.card_coe]
      calc 2 ≤ Fintype.card S := hS
        _ = (Fintype.card S) ^ 1 := (pow_one _).symm
        _ ≤ (Fintype.card S) ^ Λ'.card := Nat.pow_le_pow_right Fintype.card_pos hΛ'_pos
    refine ⟨hN', fun _ => ?_⟩
    obtain ⟨hmin0, hbins⟩ := hcledos_loc Λ' hΛ'conn ⟨x₀, hx₀, hx₀_ball⟩
    rw [hmin0, sub_zero]
    by_contra hlt
    push Not at hlt
    have hcard0 := hbins 0
    have hm0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    rw [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, hm0, zero_mul, add_zero]
      at hcard0
    let j₀ : Fin (Fintype.card (↥Λ' → S)) := ⟨Fintype.card (↥Λ' → S) - 1, by omega⟩
    let j₁ : Fin (Fintype.card (↥Λ' → S)) := ⟨Fintype.card (↥Λ' → S) - 2, by omega⟩
    have hsub : ({j₀, j₁} : Finset (Fin (Fintype.card (↥Λ' → S)))) ⊆
        Finset.univ.filter fun i =>
          0 ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i ∧
            (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i < δ := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl
      · exact ⟨by linarith [hmin0], by linarith [hmin0]⟩
      · have hge0 : (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ j₀ ≤
            (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ j₁ :=
          (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀_antitone
            (by dsimp [j₀, j₁]; simp only [Fin.le_def]; omega)
        exact ⟨by linarith [hmin0], hlt⟩
    have hpair : ({j₀, j₁} : Finset (Fin (Fintype.card (↥Λ' → S)))).card = 2 := by
      refine Finset.card_pair ?_
      intro h
      have : (Fintype.card (↥Λ' → S) - 1 : ℕ) = Fintype.card (↥Λ' → S) - 2 :=
        congrArg Fin.val h
      omega
    have hle2 : (2 : ℝ) ≤ 1 := by
      have hc : (2 : ℕ) ≤ (Finset.univ.filter fun i =>
          0 ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i ∧
            (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀ i < δ).card := by
        rw [← hpair]
        exact Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hc).trans hcard0
    linarith
  obtain ⟨x_base⟩ := hXconn.nonempty
  have hfLI_nn : 0 ≤ fLI (X.card : ℝ) :=
    hfLI_nonneg (X.card : ℝ) (Set.mem_Ici.mpr (Nat.cast_nonneg _))
  have hf_pos : 1 ≤ fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m) := by
    have hpow_ge : 1 ≤ 1 + (X.card : ℝ) ^ m := by
      have : 0 ≤ (X.card : ℝ) ^ m := by positivity
      linarith
    nlinarith
  have hr_pos : 0 < r := lt_trans hR₀ hr
  let Λ' : Finset Λ := fattening G X r
  have hΛ'sub : Λ' ⊆ Finset.univ := Finset.subset_univ _
  have hXΛ' : X ⊆ Λ' := QuantumSpin.subset_fattening G hr_pos.le
  have hΛ'conn : IsConnectedSubgraph G Λ' := connected_fattening G hG hXconn hr_pos.le
  have hΛ'ball : ∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ' :=
    ⟨x_base.1, hXΛ' x_base.2, graphBall_subset_fattening G x_base.2 hr⟩
  obtain ⟨hNΛ', hgapΛ'⟩ := hsub_gap Λ' hΛ'conn hΛ'ball
  let hH_univ := Φ.isHermitian_localHamiltonian Finset.univ
  let hH_Λ' := Φ.isHermitian_localHamiltonian Λ'
  have hembed_eq : localEmbed hXsub A = localEmbed (hXΛ'.trans hΛ'sub) A := rfl
  let T1 : ℂ := (gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
      localEmbed (hXΛ'.trans hΛ'sub) A).trace -
    (gibbsDensityMatrix (Φ.localHamiltonian Λ') β * localEmbed hXΛ' A).trace
  let T2 : ℂ := (gibbsDensityMatrix (Φ.localHamiltonian Λ') β * localEmbed hXΛ' A).trace -
    (groundStateProj hH_Λ' * localEmbed hXΛ' A).trace
  let T3 : ℂ := (groundStateProj hH_Λ' * localEmbed hXΛ' A).trace -
    (groundStateProj hH_univ * localEmbed (hXΛ'.trans hΛ'sub) A).trace
  have htri : ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β * localEmbed hXsub A).trace -
      (groundStateProj hH_univ * localEmbed hXsub A).trace‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
    rw [hembed_eq]
    calc ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
            localEmbed (hXΛ'.trans hΛ'sub) A).trace -
          (groundStateProj hH_univ * localEmbed (hXΛ'.trans hΛ'sub) A).trace‖
        = ‖T1 + T2 + T3‖ := by congr 1; dsimp [T1, T2, T3]; ring
      _ ≤ ‖T1 + T2‖ + ‖T3‖ := norm_add_le _ _
      _ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by gcongr; exact norm_add_le _ _
  have hT13 : ‖T1‖ + ‖T3‖ ≤
      2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * zeLI r) := by
    have hze_r_nonneg : 0 ≤ zeLI r :=
      nonneg_of_antitoneOn_tendsto_zero hzeLI_anti hzeLI_tend hr_pos.le
    by_cases hcompl : (Finset.univ \ Λ').Nonempty
    · have hdist : r ≤ setDist G X (Finset.univ \ Λ') :=
        QuantumSpin.le_setDist_sdiff_fattening G ⟨x_base.1, x_base.2⟩ hcompl
      have hze_le_r : zeLI (setDist G X (Finset.univ \ Λ')) ≤ zeLI r :=
        hzeLI_anti (Set.mem_Ici.mpr hr_pos.le)
          (Set.mem_Ici.mpr (hr_pos.le.trans hdist)) hdist
      have hze0 : 0 ≤ zeLI (setDist G X (Finset.univ \ Λ')) :=
        nonneg_of_antitoneOn_tendsto_zero hzeLI_anti hzeLI_tend (hr_pos.le.trans hdist)
      have h1 : ‖T1‖ ≤ ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) :=
        hLI_all β hβ_pos Λ' hΛ'sub hΛ'conn hΛ'ball X hXΛ' hXconn A
      have h3 : ‖T3‖ ≤ ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) := by
        dsimp [T3]
        rw [norm_sub_rev]
        exact localIndistinguishability_groundState G hG Φ
          ⟨hfLI_nonneg, hfLI_mono, hzeLI_anti, hzeLI_tend, le_rfl, hLI_all⟩ hδ hsub_gap
          hΛ'sub hΛ'conn hΛ'ball hXΛ' hXconn A
      have hfLI_le : fLI (X.card : ℝ) ≤ fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m) := by
        have : 0 ≤ C_m * (1 + (X.card : ℝ) ^ m) := by positivity
        linarith
      have hstep : ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) ≤
          ‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * zeLI r := by
        calc ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ'))
            ≤ ‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
                zeLI (setDist G X (Finset.univ \ Λ')) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfLI_le (norm_nonneg A)) hze0
          _ ≤ ‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * zeLI r :=
              mul_le_mul_of_nonneg_left hze_le_r (by positivity)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hcompl
      have hΛ'_eq : Λ' = Finset.univ := Finset.Subset.antisymm hΛ'sub hcompl
      obtain ⟨h1_eq, h3_eq⟩ := trace_eq_of_finset_eq Φ hΛ'_eq.symm (hXΛ'.trans hΛ'sub) hXΛ' A β
      have hT1_0 : T1 = 0 := sub_eq_zero.mpr h1_eq
      have hT3_0 : T3 = 0 := sub_eq_zero.mpr h3_eq.symm
      rw [hT1_0, hT3_0, norm_zero, zero_add]
      have hnonneg : 0 ≤ ‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * zeLI r :=
        mul_nonneg (mul_nonneg (norm_nonneg A) (by linarith)) hze_r_nonneg
      linarith
  have hT2 : ‖T2‖ ≤
      2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
        (C_m * (1 + (1 + Cvol * r ^ D) ^ m) * Real.exp (-δ * β))) := by
    obtain ⟨hmin0, hbins⟩ := hcledos_loc Λ' hΛ'conn hΛ'ball
    have hgap0 := hgapΛ' hNΛ'
    let N' : ℕ := Fintype.card (↥Λ' → S)
    let e := Fintype.equivOfCardEq (Fintype.card_fin N')
    let j₀ : Fin N' := ⟨N' - 1, by omega⟩
    let Z : ℝ := ∑ j : Λ' → S, Real.exp (-β * hH_Λ'.eigenvalues j)
    have hZ_eq : Z = ∑ j : Fin N', Real.exp (-β * hH_Λ'.eigenvalues₀ j) := by
      have hcomp := Equiv.sum_comp e (fun j : Λ' → S => Real.exp (-β * hH_Λ'.eigenvalues j))
      refine hcomp.symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hH_Λ'.eigenvalues_apply_equivOfCardEq]
    have hZ_split : Z = 1 + ∑ j ∈ Finset.univ.erase j₀, Real.exp (-β * hH_Λ'.eigenvalues₀ j) := by
      rw [hZ_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hmin0, mul_zero,
        Real.exp_zero]
    have hZ_ge_one : 1 ≤ Z := by
      rw [hZ_split]
      linarith [Finset.sum_nonneg (s := Finset.univ.erase j₀)
        (fun j _ => (Real.exp_pos (-β * hH_Λ'.eigenvalues₀ j)).le)]
    have hZ_pos : 0 < Z := by linarith
    have hgap_δ : ∀ j ∈ Finset.univ.erase j₀, δ ≤ hH_Λ'.eigenvalues₀ j := by
      intro j hj
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hj_le : j ≤ ⟨N' - 2, by omega⟩ := by
        change (j : ℕ) ≤ N' - 2
        have : (j : ℕ) < N' := j.isLt
        have : (j : ℕ) ≠ N' - 1 := fun h => hj_ne (Fin.ext h)
        omega
      have hanti := hH_Λ'.eigenvalues₀_antitone hj_le
      linarith only [hmin0, hgap0, hanti]
    let q_exp : ℝ := ((Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)
    have hΛ'_card_ge1 : (1 : ℝ) ≤ (Λ'.card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x_base.1, hXΛ' x_base.2⟩)
    have hq_nonneg : 0 ≤ q_exp := by positivity
    have hratio : 2 * (Z - 1) / Z ≤
        2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by
      by_cases hlarge : 1 / 2 ≤ (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)
      · have hratio_le2 : 2 * (Z - 1) / Z ≤ 2 := by
          rw [div_le_iff₀ hZ_pos]
          linarith only [hZ_ge_one]
        have hrhs_ge2 :
            2 ≤ 2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by
          have hc2 := two_le_cledosGeomConst m
          calc (2 : ℝ) = 2 * 2 * (1 / 2) := by ring
            _ ≤ 2 * cledosGeomConst m * ((1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)) := by
                gcongr
            _ = 2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by ring
        exact hratio_le2.trans hrhs_ge2
      · push Not at hlarge
        have hq_le_half : q_exp ≤ 1 / 2 := by
          have hle : q_exp ≤ (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by
            dsimp [q_exp]; gcongr; linarith
          exact hle.trans hlarge.le
        let bin : Fin N' → ℕ := fun j => Nat.floor (hH_Λ'.eigenvalues₀ j / δ)
        let Kmax : ℕ := (Finset.univ.erase j₀).sup bin
        have hbin_mem : ∀ j ∈ Finset.univ.erase j₀, bin j ∈ Finset.Icc 1 Kmax := by
          intro j hj
          rw [Finset.mem_Icc]
          refine ⟨?_, Finset.le_sup hj⟩
          have hge1 : (1 : ℝ) ≤ hH_Λ'.eigenvalues₀ j / δ :=
            (one_le_div hδ).mpr (hgap_δ j hj)
          rw [Nat.le_floor_iff (by positivity), Nat.cast_one]
          exact hge1
        have hZ_sub : Z - 1 ≤ cledosGeomConst m * q_exp := by
          have hsub_eq : Z - 1 =
              ∑ j ∈ Finset.univ.erase j₀, Real.exp (-β * hH_Λ'.eigenvalues₀ j) := by
            linarith only [hZ_split]
          rw [hsub_eq, ← Finset.sum_fiberwise_of_maps_to hbin_mem]
          calc ∑ k ∈ Finset.Icc 1 Kmax,
                ∑ j ∈ (Finset.univ.erase j₀).filter (fun j => bin j = k),
                  Real.exp (-β * hH_Λ'.eigenvalues₀ j)
              ≤ ∑ k ∈ Finset.Icc 1 Kmax, (1 + (k : ℝ) ^ m) * q_exp ^ k := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hbin_sub : (Finset.univ.erase j₀).filter (fun j => bin j = k) ⊆
                    Finset.univ.filter fun j : Fin N' =>
                      (k : ℝ) * δ ≤ hH_Λ'.eigenvalues₀ j ∧
                        hH_Λ'.eigenvalues₀ j < ((k + 1 : ℕ) : ℝ) * δ := by
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                    true_and] at hj ⊢
                  have hj_er : j ∈ Finset.univ.erase j₀ :=
                    Finset.mem_erase.mpr ⟨hj.1.1, Finset.mem_univ _⟩
                  have hnonneg : 0 ≤ hH_Λ'.eigenvalues₀ j / δ :=
                    div_nonneg (by linarith only [hgap_δ j hj_er, hδ]) hδ.le
                  have hfl1 : (k : ℝ) ≤ hH_Λ'.eigenvalues₀ j / δ := by
                    rw [← hj.2]; exact Nat.floor_le hnonneg
                  have hfl2 : hH_Λ'.eigenvalues₀ j / δ < (k + 1 : ℕ) := by
                    rw [← hj.2]; dsimp [bin]; push_cast
                    exact Nat.lt_floor_add_one (hH_Λ'.eigenvalues₀ j / δ)
                  exact ⟨(le_div_iff₀ hδ).mp hfl1, (div_lt_iff₀ hδ).mp hfl2⟩
                have hterm_le : ∀ j ∈ (Finset.univ.erase j₀).filter (fun j => bin j = k),
                    Real.exp (-β * hH_Λ'.eigenvalues₀ j) ≤ (Real.exp (-δ * β)) ^ k := by
                  intro j hj
                  have hge_kδ : (k : ℝ) * δ ≤ hH_Λ'.eigenvalues₀ j :=
                    (Finset.mem_filter.mp (hbin_sub hj)).2.1
                  rw [← Real.exp_nat_mul, Real.exp_le_exp]
                  nlinarith only [hge_kδ, hβ_pos]
                calc ∑ j ∈ (Finset.univ.erase j₀).filter (fun j => bin j = k),
                      Real.exp (-β * hH_Λ'.eigenvalues₀ j)
                    ≤ ∑ _j ∈ (Finset.univ.erase j₀).filter (fun j => bin j = k),
                        (Real.exp (-δ * β)) ^ k := Finset.sum_le_sum hterm_le
                  _ = (((Finset.univ.erase j₀).filter (fun j => bin j = k)).card : ℝ) *
                        (Real.exp (-δ * β)) ^ k := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (1 + ((k : ℝ) ^ m) * ((Λ'.card : ℝ) ^ (m * k))) *
                        (Real.exp (-δ * β)) ^ k := by
                      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                      exact (Nat.cast_le.mpr (Finset.card_le_card hbin_sub)).trans (hbins k)
                  _ ≤ (1 + (k : ℝ) ^ m) * q_exp ^ k := by
                      have hpow_mk : ((Λ'.card : ℝ) ^ (m * k)) * (Real.exp (-δ * β)) ^ k =
                          q_exp ^ k := by
                        dsimp [q_exp]; rw [mul_pow, ← pow_mul]
                      have h1_le : (Real.exp (-δ * β)) ^ k ≤ q_exp ^ k := by
                        refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ k
                        have h1 : (1 : ℝ) ≤ (Λ'.card : ℝ) ^ m := one_le_pow₀ hΛ'_card_ge1
                        dsimp [q_exp]; nlinarith only [h1, Real.exp_pos (-δ * β)]
                      calc (1 + ((k : ℝ) ^ m) * ((Λ'.card : ℝ) ^ (m * k))) *
                              (Real.exp (-δ * β)) ^ k
                          = (Real.exp (-δ * β)) ^ k +
                              (k : ℝ) ^ m *
                                (((Λ'.card : ℝ) ^ (m * k)) * (Real.exp (-δ * β)) ^ k) := by
                            ring
                        _ = (Real.exp (-δ * β)) ^ k + (k : ℝ) ^ m * q_exp ^ k := by rw [hpow_mk]
                        _ ≤ q_exp ^ k + (k : ℝ) ^ m * q_exp ^ k := by
                            have : 0 ≤ (k : ℝ) ^ m := by positivity
                            nlinarith only [h1_le, this]
                        _ = (1 + (k : ℝ) ^ m) * q_exp ^ k := by ring
            _ ≤ cledosGeomConst m * q_exp := sum_Icc_one_add_pow_mul_pow_le hq_nonneg hq_le_half
        calc 2 * (Z - 1) / Z ≤ 2 * (Z - 1) / 1 := by gcongr
          _ = 2 * (Z - 1) := div_one _
          _ ≤ 2 * (cledosGeomConst m * q_exp) := by linarith only [hZ_sub]
          _ ≤ 2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β) := by
              have hc_pos : 0 < cledosGeomConst m := by linarith [two_le_cledosGeomConst m]
              have hexp_nn : 0 ≤ Real.exp (-δ * β) := (Real.exp_pos _).le
              dsimp [q_exp]
              nlinarith only [hc_pos, hexp_nn]
    have hpart := norm_gibbsDensity_sub_groundStateProj_le_shifted hH_Λ' hδ hNΛ'
      hgap0 β (localEmbed hXΛ' A)
    simp only [hmin0, sub_zero] at hpart
    have hT2_raw : ‖T2‖ ≤
        ‖A‖ * (2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)) := by
      calc ‖T2‖
          ≤ ‖localEmbed hXΛ' A‖ *
              (2 * ((∑ j : Λ' → S, Real.exp (-β * hH_Λ'.eigenvalues j)) - 1) /
                ∑ j : Λ' → S, Real.exp (-β * hH_Λ'.eigenvalues j)) := hpart
        _ ≤ ‖A‖ *
              (2 * cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) * Real.exp (-δ * β)) :=
            mul_le_mul (norm_localEmbed_le hXΛ' A) hratio
              (div_nonneg (by linarith only [hZ_ge_one]) hZ_pos.le) (norm_nonneg A)
    have hvol_Λ' : (Λ'.card : ℝ) ≤ (X.card : ℝ) * (1 + Cvol * r ^ D) :=
      card_fattening_le G hvol X hr_pos
    have hpow_Λ' : 1 + (Λ'.card : ℝ) ^ m ≤
        (1 + (X.card : ℝ) ^ m) * (1 + (1 + Cvol * r ^ D) ^ m) := by
      have h1 : (Λ'.card : ℝ) ^ m ≤ ((X.card : ℝ) * (1 + Cvol * r ^ D)) ^ m :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hvol_Λ' m
      rw [mul_pow] at h1
      have hnonneg1 : 0 ≤ (X.card : ℝ) ^ m := by positivity
      have hnonneg2 : 0 ≤ (1 + Cvol * r ^ D) ^ m := by positivity
      nlinarith only [h1, hnonneg1, hnonneg2]
    have hpow_nn : 0 ≤ (X.card : ℝ) ^ m := by positivity
    have hCm_prod : cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) ≤
        (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
          (C_m * (1 + (1 + Cvol * r ^ D) ^ m)) := by
      have h1 : cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m) ≤
          C_m * ((1 + (X.card : ℝ) ^ m) * (1 + (1 + Cvol * r ^ D) ^ m)) :=
        mul_le_mul hCm_ge_geom hpow_Λ' (by positivity) hCm_pos.le
      have hsum_ge : 1 + (X.card : ℝ) ^ m ≤
          fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m) := by
        nlinarith only [hfLI_nn, hCm_ge2, hpow_nn]
      have hstep_a : C_m * (1 + (X.card : ℝ) ^ m) ≤
          (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * C_m := by
        nlinarith only [hsum_ge, hCm_pos]
      have hstep_b : (C_m * (1 + (X.card : ℝ) ^ m)) * (1 + (1 + Cvol * r ^ D) ^ m) ≤
          ((fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * C_m) *
            (1 + (1 + Cvol * r ^ D) ^ m) :=
        mul_le_mul_of_nonneg_right hstep_a (by positivity)
      linarith only [h1, hstep_b]
    have hscale_nn : 0 ≤ 2 * (‖A‖ * Real.exp (-δ * β)) := by positivity
    have hT2_scaled :
        (2 * (‖A‖ * Real.exp (-δ * β))) * (cledosGeomConst m * (1 + (Λ'.card : ℝ) ^ m)) ≤
        (2 * (‖A‖ * Real.exp (-δ * β))) *
          ((fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
            (C_m * (1 + (1 + Cvol * r ^ D) ^ m))) :=
      mul_le_mul_of_nonneg_left hCm_prod hscale_nn
    linarith only [hT2_raw, hT2_scaled]
  calc ‖(gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β * localEmbed hXsub A).trace -
        (groundStateProj (Φ.isHermitian_localHamiltonian Finset.univ) *
          localEmbed hXsub A).trace‖
      ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := htri
    _ = (‖T1‖ + ‖T3‖) + ‖T2‖ := by ring
    _ ≤ 2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) * zeLI r) +
          2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
            (C_m * (1 + (1 + Cvol * r ^ D) ^ m) * Real.exp (-δ * β))) := by
        linarith only [hT13, hT2]
    _ = 2 * (‖A‖ * (fLI (X.card : ℝ) + C_m * (1 + (X.card : ℝ) ^ m)) *
          (zeLI r + C_m * (1 + (1 + Cvol * r ^ D) ^ m) * Real.exp (-δ * β))) := by ring

end NoninteractingCounting

end Papers.arxiv_2610_25249
