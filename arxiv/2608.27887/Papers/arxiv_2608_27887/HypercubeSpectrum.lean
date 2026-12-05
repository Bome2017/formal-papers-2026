module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jang Soo Kim, Victor Reiner, and
Laura Schoenzeit, "Note on adjacency spectra for twice punctured hypercubes",
arXiv:2608.27887 (v1), https://arxiv.org/abs/2608.27887v1. Original paper copyright (c) 2026
Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

/-!
# The Hypercube Graph on $\mathbb{Z}_2^n$, Walsh Characters, and Adjacency Eigenspaces

This module formalizes Section 2 of Jang Soo Kim, Victor Reiner,
and Laura Schoenzeit, *Note on adjacency spectra for twice punctured hypercubes*
(`arXiv:2608.27887v1`), modeling the $n$-dimensional hypercube graph $Q_n$ directly on
$\mathbb{Z}_2^n$ (`Fin n → ZMod 2`), its real vertex function space
$V = \mathbb{R}^{\mathbb{Z}_2^n}$ (`(Fin n → ZMod 2) → ℝ`), the coordinate-permutation action of
$S_n$ (`Equiv.Perm (Fin n)`), and the Walsh character eigenbasis $\{E_u\}$.

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- **Hypercube graph $Q_n$ on $\mathbb{Z}_2^n$ and Hamming weight**: `zeroZModVertex`,
  `allOnesZModVertex`, `zeroZModVertex_ne_allOnesZModVertex_iff`, `zmodHammingWeight`,
  `zmodHammingWeight_eq_card_ones`, `zmodHammingWeight_eq_hammingDist_zero`,
  `zmodHammingWeight_zeroZModVertex`, `zmodHammingWeight_allOnesZModVertex`, `zmodHammingWeight_le`,
  `zmodHypercubeGraph`, `zmodHypercubeGraph_adj_iff_hammingDist`,
  `zmodHypercubeGraph_adj_iff_exists_add_single`, `zmodHypercubeIsoHypercubeGraph`,
  `isBipartite_zmodHypercubeGraph`.
- **Vertex function space $V = \mathbb{R}^{\mathbb{Z}_2^n}$ and $S_n$-action**:
  `zmodCubeBasisVec`, `dotProduct_zmodCubeBasisVec`,
  `adjMatrix_zmodHypercubeGraph_mulVec_basisVec`,
  `adjMatrix_zmodHypercubeGraph_toLin'_basisVec`, `permZModCube`, `permZModHypercubeIso`,
  `exists_permZModCube_eq_iff_zmodHammingWeight_eq`, `permZModCubeLin`,
  `permZModCubeLin_basisVec`, `permZModCubeLin_mul`, `dotProduct_permZModCubeLin`,
  `toLin'_adjMatrix_zmodHypercubeGraph_comp_permZModCubeLin`, `permZModCubeLin_mem_eigenspace_iff`,
  `map_permZModCubeLin_eigenspace`.
- **Walsh characters $E_u$, weight subspaces $V_{n-2k}$, and spectral decomposition**:
  `zmodDot`, `zmodSign`, `hypercubeWalshVec`, `hypercubeWeightSpace`,
  `dotProduct_hypercubeWalshVec`, `hypercubeWalshBasis`,
  `adjMatrix_zmodHypercubeGraph_mulVec_walshVec`,
  `hasEigenvector_adjMatrix_zmodHypercubeGraph_walshVec`, `eigenspace_zmodHypercubeGraph_eq`,
  `finrank_hypercubeWeightSpace`, `eigenvalueMultiplicity_zmodHypercubeGraph`,
  `charpoly_adjMatrix_zmodHypercubeGraph`, `mem_spectrumMultiset_zmodHypercubeGraph_iff`,
  `permZModWeightSlice`, `hypercubeWeightBasis`, `permHypercubeWeightSpaceLin`,
  `zmodWeightSliceEquivPowersetCard`, `permPowersetCard`, `permPowersetCardLin`,
  `hypercubeWeightSpaceEquivPowersetCard`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`),
Section 2 (`\label{sec:hypercube-review}`, lines 280–347):
- Hypercube $Q_n$ on $\mathbb{Z}_2^n$, antipodal vertices $\mathbb{0}_n, \mathbb{1}_n$, and Hamming
  weight $\omega(u)$ (lines 128, 284–294): `zeroZModVertex`, `allOnesZModVertex`,
  `zeroZModVertex_ne_allOnesZModVertex_iff`, `zmodHammingWeight`, `zmodHammingWeight_eq_card_ones`,
  `zmodHammingWeight_eq_hammingDist_zero`, `zmodHypercubeGraph`,
  `zmodHypercubeGraph_adj_iff_hammingDist`, `zmodHypercubeIsoHypercubeGraph`,
  `isBipartite_zmodHypercubeGraph`.
- Standard basis $\{\mathbf{e}_u\}$, equation `\label{eq:AQn}`, and $S_n$-action on $Q_n$ and $V$
  (lines 296–306): `zmodCubeBasisVec`, `dotProduct_zmodCubeBasisVec`,
  `adjMatrix_zmodHypercubeGraph_mulVec_basisVec`, `adjMatrix_zmodHypercubeGraph_toLin'_basisVec`,
  `permZModCube`, `permZModHypercubeIso`, `permZModCubeLin`, `permZModCubeLin_mem_eigenspace_iff`,
  `map_permZModCubeLin_eigenspace`.
- $\mathbb{Z}_2$-dot product, Walsh characters $E_u$, $\sigma(E_u) = E_{\sigma(u)}$, and subspace
  `\label{eq:hypercube-eigenspaces}` (lines 308–322): `zmodDot`, `zmodSign`, `hypercubeWalshVec`,
  `permZModCubeLin_hypercubeWalshVec`, `hypercubeWeightSpace`.
- Proposition 1 and eigenvalue equation
  `\label{eqn:eigenvector-equation-for-Eu}` (lines 326–346): `dotProduct_hypercubeWalshVec`,
  `hypercubeWalshBasis`, `adjMatrix_zmodHypercubeGraph_mulVec_walshVec`,
  `hasEigenvector_adjMatrix_zmodHypercubeGraph_walshVec`, `eigenspace_zmodHypercubeGraph_eq`,
  `finrank_hypercubeWeightSpace`, `eigenvalueMultiplicity_zmodHypercubeGraph`,
  `charpoly_adjMatrix_zmodHypercubeGraph`, `mem_spectrumMultiset_zmodHypercubeGraph_iff`,
  `hypercubeWeightBasis`, `zmodWeightSliceEquivPowersetCard`,
  `hypercubeWeightSpaceEquivPowersetCard`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2608_27887
open Finset Function SimpleGraph
open scoped Matrix Polynomial
/-! ### 1. Hypercube Graph $Q_n$ on $\mathbb{Z}_2^n$, Antipodal Vertices, and Hamming Weight -/

section ZModTwoHelpers
private lemma zmod_two_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  fin_cases x
  · exact ⟨fun h ↦ (h rfl).elim, nofun⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ nofun⟩
private lemma zmod_two_eq_if_eq_one (x : ZMod 2) : (if x = 1 then (1 : ZMod 2) else 0) = x := by
  fin_cases x <;> rfl
private lemma zmod_two_add_eq_zero_iff {x y : ZMod 2} : x + y = 0 ↔ x = y := by
  fin_cases x <;> fin_cases y <;> constructor <;> intro h <;> first | rfl | cases h
private lemma zmod_two_ne_iff_eq_add_one {x y : ZMod 2} : x ≠ y ↔ y = x + 1 := by
  rcases eq_or_ne x 0 with rfl | hx <;> rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ nomatch h⟩
  · rw [zmod_two_ne_zero_iff.mp hy]; exact ⟨fun _ ↦ rfl, fun _ h ↦ nomatch h⟩
  · rw [zmod_two_ne_zero_iff.mp hx]; exact ⟨fun _ ↦ rfl, fun _ h ↦ nomatch h⟩
  · rw [zmod_two_ne_zero_iff.mp hx, zmod_two_ne_zero_iff.mp hy]
    exact ⟨fun h ↦ (h rfl).elim, fun h ↦ nomatch h⟩
private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
end ZModTwoHelpers

section ZModCubeCarriers
/-- The all-zeros vertex $\mathbb{0}_n = (0, \dots, 0)$ in $\mathbb{Z}_2^n$. -/
def zeroZModVertex (n : ℕ) : Fin n → ZMod 2 := 0
theorem zeroZModVertex_def (n : ℕ) : zeroZModVertex n = 0 := rfl
@[simp, grind =] theorem zeroZModVertex_apply (n : ℕ) (i : Fin n) : zeroZModVertex n i = 0 := rfl
/-- The all-ones vertex $\mathbb{1}_n = (1, \dots, 1)$ in $\mathbb{Z}_2^n$. -/
def allOnesZModVertex (n : ℕ) : Fin n → ZMod 2 := fun _ ↦ 1
theorem allOnesZModVertex_def (n : ℕ) : allOnesZModVertex n = fun _ ↦ 1 := rfl
@[simp, grind =]
theorem allOnesZModVertex_apply (n : ℕ) (i : Fin n) : allOnesZModVertex n i = 1 := rfl
/-- The antipodal vertices $\mathbb{0}_n$ and $\mathbb{1}_n$ coincide if and only if $n = 0$. -/
theorem zeroZModVertex_eq_allOnesZModVertex_iff {n : ℕ} :
    zeroZModVertex n = allOnesZModVertex n ↔ n = 0 := by
  rcases n with _ | m
  · exact ⟨fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ (Nat.succ_ne_zero m h).elim⟩
    have h0 := congrFun h 0
    simp only [zeroZModVertex_apply, allOnesZModVertex_apply] at h0
    exact nomatch h0
/-- The antipodal vertices $\mathbb{0}_n$ and $\mathbb{1}_n$ are distinct iff $1 \le n$. -/
theorem zeroZModVertex_ne_allOnesZModVertex_iff {n : ℕ} :
    zeroZModVertex n ≠ allOnesZModVertex n ↔ 1 ≤ n := by
  rw [ne_eq, zeroZModVertex_eq_allOnesZModVertex_iff]; omega
/-- The Hamming weight $\omega(u) = \#\{i : u_i = 1\}$ of $u \in \mathbb{Z}_2^n$. -/
def zmodHammingWeight {n : ℕ} (u : Fin n → ZMod 2) : ℕ := hammingNorm u
theorem zmodHammingWeight_def {n : ℕ} (u : Fin n → ZMod 2) :
    zmodHammingWeight u = hammingNorm u := rfl
/-- `zmodHammingWeight u` counts the coordinates $i$ at which $u_i = 1$. -/
theorem zmodHammingWeight_eq_card_ones {n : ℕ} (u : Fin n → ZMod 2) :
    zmodHammingWeight u = #(Finset.univ.filter fun i ↦ u i = 1) := by
  rw [zmodHammingWeight_def, hammingNorm]; congr 1; ext i; simp [zmod_two_ne_zero_iff]
/-- The Hamming weight $\omega(u)$ equals $d(u, \mathbb{0}_n)$. -/
theorem zmodHammingWeight_eq_hammingDist_zero {n : ℕ} (u : Fin n → ZMod 2) :
    zmodHammingWeight u = hammingDist u (zeroZModVertex n) := by
  rw [zmodHammingWeight_def, zeroZModVertex_def, hammingDist_zero_right]
@[simp, grind =]
theorem zmodHammingWeight_zeroZModVertex (n : ℕ) : zmodHammingWeight (zeroZModVertex n) = 0 :=
  hammingNorm_zero
/-- A vertex `u : Fin n → ZMod 2` has Hamming weight `0` iff `u = zeroZModVertex n`. -/
theorem zmodHammingWeight_eq_zero_iff_eq_zeroZModVertex {n : ℕ} {u : Fin n → ZMod 2} :
    zmodHammingWeight u = 0 ↔ u = zeroZModVertex n := hammingNorm_eq_zero
@[simp, grind =] theorem zmodHammingWeight_allOnesZModVertex (n : ℕ) :
    zmodHammingWeight (allOnesZModVertex n) = n := by rw [zmodHammingWeight_eq_card_ones]; simp
/-- Every vertex `u : Fin n → ZMod 2` has Hamming weight at most `n`. -/
theorem zmodHammingWeight_le {n : ℕ} (u : Fin n → ZMod 2) : zmodHammingWeight u ≤ n :=
  (hammingNorm_le_card_fintype (x := u)).trans_eq (Fintype.card_fin n)
/-- A vertex `u : Fin n → ZMod 2` has Hamming weight `n` iff `u = allOnesZModVertex n`. -/
theorem zmodHammingWeight_eq_iff_eq_allOnesZModVertex {n : ℕ} {u : Fin n → ZMod 2} :
    zmodHammingWeight u = n ↔ u = allOnesZModVertex n := by
  have hcard := Finset.card_filter_eq_iff (p := fun i : Fin n ↦ u i = 1) (s := Finset.univ)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, forall_true_left] at hcard
  rw [zmodHammingWeight_eq_card_ones, hcard]
  exact ⟨fun h ↦ funext h, fun h i ↦ by rw [h, allOnesZModVertex_apply]⟩
/-- The $n$-dimensional hypercube graph $Q_n$ on $\mathbb{Z}_2^n$ (`Fin n → ZMod 2`). -/
def zmodHypercubeGraph (n : ℕ) : SimpleGraph (Fin n → ZMod 2) := hammingGraph (Fin n) (ZMod 2)
theorem zmodHypercubeGraph_def (n : ℕ) : zmodHypercubeGraph n = hammingGraph (Fin n) (ZMod 2) :=
  rfl
/-- Decidable adjacency instance for `zmodHypercubeGraph n`. -/
instance instDecidableRelZModHypercubeGraphAdj (n : ℕ) :
    DecidableRel (zmodHypercubeGraph n).Adj :=
  inferInstanceAs (DecidableRel (hammingGraph (Fin n) (ZMod 2)).Adj)
/-- Adjacency in `zmodHypercubeGraph n` is equivalent to unit Hamming distance. -/
@[simp, grind =] theorem zmodHypercubeGraph_adj_iff_hammingDist {n : ℕ} {u v : Fin n → ZMod 2} :
    (zmodHypercubeGraph n).Adj u v ↔ hammingDist u v = 1 :=
  hammingGraph_adj_iff_hammingDist_eq_one
/-- Flipping coordinate `i` of `u` via `u + Pi.single i 1` produces an adjacent vertex in $Q_n$. -/
theorem adj_zmodHypercubeGraph_add_single {n : ℕ} (u : Fin n → ZMod 2) (i : Fin n) :
    (zmodHypercubeGraph n).Adj u (u + Pi.single i 1) := by
  rw [zmodHypercubeGraph_def, hammingGraph_adj]
  exact ⟨i, by simp, fun j hj ↦ by simp [Pi.single_eq_of_ne hj]⟩
/-- Adjacency in `zmodHypercubeGraph n` holds iff `v = u + Pi.single i 1` for some `i : Fin n`. -/
theorem zmodHypercubeGraph_adj_iff_exists_add_single {n : ℕ} {u v : Fin n → ZMod 2} :
    (zmodHypercubeGraph n).Adj u v ↔ ∃ i : Fin n, v = u + Pi.single i 1 := by
  refine ⟨fun hadj ↦ ?_, fun ⟨i, hv⟩ ↦ hv ▸ adj_zmodHypercubeGraph_add_single u i⟩
  rw [zmodHypercubeGraph_def, hammingGraph_adj] at hadj
  obtain ⟨i, hne, heq⟩ := hadj
  refine ⟨i, funext fun j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · simpa using zmod_two_ne_iff_eq_add_one.mp hne
  · simp [Pi.single_eq_of_ne hji, (heq j hji).symm]
/-- Adding `Pi.single · 1` to `u : Fin n → ZMod 2` is injective in `i : Fin n`. -/
theorem add_single_one_injective {n : ℕ} (u : Fin n → ZMod 2) :
    Function.Injective fun i : Fin n ↦ u + Pi.single i (1 : ZMod 2) := by
  intro i j hij; by_contra hne
  have hval := congrFun hij i; simp [Pi.single_eq_of_ne hne] at hval
/-- The neighbor finset of `u` in `zmodHypercubeGraph n` is `{v | hammingDist u v = 1}`. -/
theorem neighborFinset_zmodHypercubeGraph_eq_filter {n : ℕ} (u : Fin n → ZMod 2) :
    (zmodHypercubeGraph n).neighborFinset u = Finset.univ.filter fun v ↦ hammingDist u v = 1 := by
  ext v; simp
/-- The neighbor finset of `u` in `zmodHypercubeGraph n` is the image of `u + Pi.single · 1`. -/
theorem neighborFinset_zmodHypercubeGraph_eq_image {n : ℕ} (u : Fin n → ZMod 2) :
    (zmodHypercubeGraph n).neighborFinset u =
      Finset.univ.image fun i : Fin n ↦ u + Pi.single i 1 := by
  ext v; rw [mem_neighborFinset, zmodHypercubeGraph_adj_iff_exists_add_single]; simp [eq_comm]
/-- Canonical bijection `ZMod 2 ≃ Bool` mapping `0 ↦ false` and `1 ↦ true`. -/
def zmodTwoEquivBool : ZMod 2 ≃ Bool where
  toFun x := x.val == 1
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl
/-- Graph isomorphism identifying `zmodHypercubeGraph n` with `hypercubeGraph n`. -/
def zmodHypercubeIsoHypercubeGraph (n : ℕ) : zmodHypercubeGraph n ≃g hypercubeGraph n :=
  hammingGraphCongr (Equiv.refl (Fin n)) zmodTwoEquivBool
@[simp, grind =] theorem zmodHypercubeIsoHypercubeGraph_apply (n : ℕ) (u : Fin n → ZMod 2) :
    zmodHypercubeIsoHypercubeGraph n u = fun i ↦ zmodTwoEquivBool (u i) := rfl
@[simp, grind =] theorem zmodHypercubeIsoHypercubeGraph_symm_apply (n : ℕ) (x : Fin n → Bool) :
    (zmodHypercubeIsoHypercubeGraph n).symm x = fun i ↦ zmodTwoEquivBool.symm (x i) := rfl
/-- Every hypercube graph `zmodHypercubeGraph n` is bipartite. -/
theorem isBipartite_zmodHypercubeGraph (n : ℕ) : (zmodHypercubeGraph n).IsBipartite :=
  let ⟨c⟩ := isBipartite_hypercubeGraph n
  ⟨c.comp (zmodHypercubeIsoHypercubeGraph n).toHom⟩
end ZModCubeCarriers

/-! ### 2. Vertex Space $V = \mathbb{R}^{\mathbb{Z}_2^n}$, Standard Basis, and $S_n$-Action -/

section VertexSpaceAndSymmetry
/-- The standard basis vector $\mathbf{e}_u \in \mathbb{R}^{\mathbb{Z}_2^n}$ at $u$. -/
def zmodCubeBasisVec {n : ℕ} (u : Fin n → ZMod 2) : (Fin n → ZMod 2) → ℝ := Pi.single u 1
theorem zmodCubeBasisVec_def {n : ℕ} (u : Fin n → ZMod 2) : zmodCubeBasisVec u = Pi.single u 1 :=
  rfl
@[simp, grind =] theorem zmodCubeBasisVec_apply {n : ℕ} (u v : Fin n → ZMod 2) :
    zmodCubeBasisVec u v = if v = u then 1 else 0 := Pi.single_apply u (1 : ℝ) v
/-- Orthonormality of the standard basis vectors `zmodCubeBasisVec u` under `dotProduct`. -/
@[simp, grind =] theorem dotProduct_zmodCubeBasisVec {n : ℕ} (u v : Fin n → ZMod 2) :
    dotProduct (zmodCubeBasisVec u) (zmodCubeBasisVec v) = if u = v then 1 else 0 := by
  rw [zmodCubeBasisVec_def, zmodCubeBasisVec_def, single_dotProduct, one_mul, Pi.single_apply]
/-- Action of `(zmodHypercubeGraph n).adjMatrix ℝ` on a standard basis vector $\mathbf{e}_u$. -/
theorem adjMatrix_zmodHypercubeGraph_mulVec_basisVec {n : ℕ} (u : Fin n → ZMod 2) :
    ((zmodHypercubeGraph n).adjMatrix ℝ).mulVec (zmodCubeBasisVec u) =
      ∑ v ∈ Finset.univ.filter (fun v ↦ hammingDist u v = 1), zmodCubeBasisVec v := by
  ext w; rw [adjMatrix_mulVec_apply, Finset.sum_apply]; simp only [zmodCubeBasisVec_apply]
  rw [Finset.sum_ite_eq' _ u, Finset.sum_ite_eq _ w]; simp [hammingDist_comm]
/-- Action of `((zmodHypercubeGraph n).adjMatrix ℝ).toLin'` on $\mathbf{e}_u$. -/
theorem adjMatrix_zmodHypercubeGraph_toLin'_basisVec {n : ℕ} (u : Fin n → ZMod 2) :
    ((zmodHypercubeGraph n).adjMatrix ℝ).toLin' (zmodCubeBasisVec u) =
      ∑ v ∈ Finset.univ.filter (fun v ↦ hammingDist u v = 1), zmodCubeBasisVec v :=
  adjMatrix_zmodHypercubeGraph_mulVec_basisVec u
/-- Left $S_n$-action on $\mathbb{Z}_2^n$ by coordinate permutation:
$\sigma(u)_i = u_{\sigma^{-1}(i)}$. -/
def permZModCube {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ u (σ⁻¹ i)
theorem permZModCube_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ZMod 2) :
    permZModCube σ u = fun i ↦ u (σ⁻¹ i) := rfl
@[simp, grind =] theorem permZModCube_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ZMod 2)
    (i : Fin n) : permZModCube σ u i = u (σ⁻¹ i) := rfl
@[simp, grind =] theorem permZModCube_one {n : ℕ} (u : Fin n → ZMod 2) : permZModCube 1 u = u :=
  rfl
/-- Group action law `permZModCube (σ * τ) u = permZModCube σ (permZModCube τ u)`. -/
theorem permZModCube_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u : Fin n → ZMod 2) :
    permZModCube (σ * τ) u = permZModCube σ (permZModCube τ u) := by ext i; simp [mul_inv_rev]
@[simp, grind =] theorem permZModCube_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n → ZMod 2) : permZModCube σ⁻¹ (permZModCube σ u) = u := by
  rw [← permZModCube_mul, inv_mul_cancel, permZModCube_one]
@[simp, grind =] theorem permZModCube_self_inv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n → ZMod 2) : permZModCube σ (permZModCube σ⁻¹ u) = u := by
  rw [← permZModCube_mul, mul_inv_cancel, permZModCube_one]
@[simp, grind =] theorem permZModCube_zeroZModVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permZModCube σ (zeroZModVertex n) = zeroZModVertex n := rfl
@[simp, grind =] theorem permZModCube_allOnesZModVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permZModCube σ (allOnesZModVertex n) = allOnesZModVertex n := rfl
/-- Coordinate permutations preserve Hamming distance on $\mathbb{Z}_2^n$. -/
@[simp, grind =] theorem hammingDist_permZModCube {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u v : Fin n → ZMod 2) :
    hammingDist (permZModCube σ u) (permZModCube σ v) = hammingDist u v := by
  rw [hammingDist, hammingDist]
  refine Finset.card_equiv σ⁻¹ fun i ↦ ?_
  rw [Finset.mem_filter, Finset.mem_filter]; simp
/-- Coordinate permutations preserve Hamming weight on $\mathbb{Z}_2^n$. -/
@[simp, grind =] theorem zmodHammingWeight_permZModCube {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n → ZMod 2) : zmodHammingWeight (permZModCube σ u) = zmodHammingWeight u := by
  rw [zmodHammingWeight_eq_hammingDist_zero, ← permZModCube_zeroZModVertex σ,
    hammingDist_permZModCube, ← zmodHammingWeight_eq_hammingDist_zero]
/-- Two vertices in $\mathbb{Z}_2^n$ lie in the same $S_n$-orbit iff they have equal weight. -/
theorem exists_permZModCube_eq_iff_zmodHammingWeight_eq {n : ℕ} {u v : Fin n → ZMod 2} :
    (∃ σ : Equiv.Perm (Fin n), permZModCube σ u = v) ↔
      zmodHammingWeight u = zmodHammingWeight v := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ (zmodHammingWeight_permZModCube σ u).symm, fun hw ↦ ?_⟩
  have h1 : Fintype.card {i : Fin n // u i = 1} = Fintype.card {i : Fin n // v i = 1} := by
    simpa [Fintype.card_subtype, zmodHammingWeight_eq_card_ones] using hw
  have h0 : Fintype.card {i : Fin n // ¬ u i = 1} = Fintype.card {i : Fin n // ¬ v i = 1} := by
    have hu := Fintype.card_subtype_compl (fun i : Fin n ↦ u i = 1)
    have hv := Fintype.card_subtype_compl (fun i : Fin n ↦ v i = 1); omega
  let e1 : {i : Fin n // u i = 1} ≃ {i : Fin n // v i = 1} := Fintype.equivOfCardEq h1
  let e0 : {i : Fin n // ¬ u i = 1} ≃ {i : Fin n // ¬ v i = 1} := Fintype.equivOfCardEq h0
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (fun i : Fin n ↦ u i = 1)).symm.trans
      ((Equiv.sumCongr e1 e0).trans (Equiv.sumCompl (fun i : Fin n ↦ v i = 1)))
  refine ⟨σ, funext fun i ↦ ?_⟩; rw [permZModCube_apply]
  have hsymm : σ⁻¹ i = (Equiv.sumCompl fun j ↦ u j = 1)
      (Equiv.sumCongr e1.symm e0.symm ((Equiv.sumCompl fun j ↦ v j = 1).symm i)) := rfl
  by_cases hvi : v i = 1
  · rw [hsymm, Equiv.sumCompl_symm_apply_of_pos (p := fun j ↦ v j = 1) hvi, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl, (e1.symm ⟨i, hvi⟩).2, hvi]
  · have hu_inv : ¬ u (σ⁻¹ i) = 1 := by
      rw [hsymm, Equiv.sumCompl_symm_apply_of_neg (p := fun j ↦ v j = 1) hvi, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.sumCompl_apply_inr]; exact (e0.symm ⟨i, hvi⟩).2
    rw [not_not.mp (mt zmod_two_ne_zero_iff.mp hu_inv),
      not_not.mp (mt zmod_two_ne_zero_iff.mp hvi)]
/-- Graph automorphism of `zmodHypercubeGraph n` induced by `σ : Equiv.Perm (Fin n)`. -/
def permZModHypercubeIso {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    zmodHypercubeGraph n ≃g zmodHypercubeGraph n :=
  hammingGraphCongr σ (Equiv.refl (ZMod 2))
@[simp, grind =] theorem permZModHypercubeIso_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n → ZMod 2) : permZModHypercubeIso σ u = permZModCube σ u := rfl
@[simp, grind =] theorem permZModHypercubeIso_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permZModHypercubeIso σ).symm = permZModHypercubeIso σ⁻¹ := rfl
/-- Linear automorphism of $V = \mathbb{R}^{\mathbb{Z}_2^n}$ induced by `σ : Equiv.Perm (Fin n)`,
defined by $(\sigma g)(v) = g(\sigma^{-1} v)$. -/
def permZModCubeLin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Fin n → ZMod 2) → ℝ) ≃ₗ[ℝ] ((Fin n → ZMod 2) → ℝ) where
  toFun g v := g (permZModCube σ⁻¹ v)
  invFun g v := g (permZModCube σ v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv g := funext fun v ↦ by simp
  right_inv g := funext fun v ↦ by simp
/-- Definitional formula for `permZModCubeLin`. -/
theorem permZModCubeLin_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : (Fin n → ZMod 2) → ℝ) :
    permZModCubeLin σ g = fun v ↦ g (permZModCube σ⁻¹ v) := rfl
@[simp, grind =] theorem permZModCubeLin_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (g : (Fin n → ZMod 2) → ℝ) (v : Fin n → ZMod 2) :
    permZModCubeLin σ g v = g (permZModCube σ⁻¹ v) := rfl
@[simp, grind =] theorem permZModCubeLin_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permZModCubeLin σ).symm = permZModCubeLin σ⁻¹ := by
  ext g v; change g (permZModCube σ v) = g (permZModCube (σ⁻¹)⁻¹ v); simp
@[simp] theorem permZModCubeLin_one {n : ℕ} :
    permZModCubeLin (1 : Equiv.Perm (Fin n)) = LinearEquiv.refl ℝ ((Fin n → ZMod 2) → ℝ) := by
  ext g v; simp
/-- Group action law for `permZModCubeLin` as bundled linear equivalences. -/
theorem permZModCubeLin_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permZModCubeLin (σ * τ) = (permZModCubeLin τ).trans (permZModCubeLin σ) := by
  ext g v; simp [mul_inv_rev, permZModCube_mul]
/-- Pointwise left-action law for `permZModCubeLin`. -/
theorem permZModCubeLin_mul_apply {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (g : (Fin n → ZMod 2) → ℝ) :
    permZModCubeLin (σ * τ) g = permZModCubeLin σ (permZModCubeLin τ g) := by
  rw [permZModCubeLin_mul, LinearEquiv.trans_apply]
/-- `permZModCubeLin σ` permutes the standard basis vectors: $\sigma(\mathbf{e}_u) =
\mathbf{e}_{\sigma(u)}$. -/
@[simp, grind =] theorem permZModCubeLin_basisVec {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n → ZMod 2) :
    permZModCubeLin σ (zmodCubeBasisVec u) = zmodCubeBasisVec (permZModCube σ u) := by
  ext v; simp only [permZModCubeLin_apply, zmodCubeBasisVec_apply]
  refine if_ctx_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [← h, permZModCube_self_inv]
  · rw [h, permZModCube_inv_self]
/-- `permZModCubeLin σ` preserves `dotProduct` on $V$. -/
@[simp] theorem dotProduct_permZModCubeLin {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f g : (Fin n → ZMod 2) → ℝ) :
    dotProduct (permZModCubeLin σ f) (permZModCubeLin σ g) = dotProduct f g := by
  simp only [dotProduct, permZModCubeLin_apply]
  exact Equiv.sum_comp (permZModHypercubeIso σ⁻¹).toEquiv fun w ↦ f w * g w
/-- `permZModCubeLin σ` commutes with `(zmodHypercubeGraph n).adjMatrix ℝ`. -/
theorem adjMatrix_zmodHypercubeGraph_mulVec_permZModCubeLin {n : ℕ} (σ : Equiv.Perm (Fin n))
    (g : (Fin n → ZMod 2) → ℝ) :
    ((zmodHypercubeGraph n).adjMatrix ℝ).mulVec (permZModCubeLin σ g) =
      permZModCubeLin σ (((zmodHypercubeGraph n).adjMatrix ℝ).mulVec g) := by
  ext v; simp only [adjMatrix_mulVec_apply, permZModCubeLin_apply]
  exact Finset.sum_equiv (permZModHypercubeIso σ⁻¹).toEquiv (fun _ ↦ by simp) fun _ _ ↦ rfl
/-- `permZModCubeLin σ` commutes with `((zmodHypercubeGraph n).adjMatrix ℝ).toLin'`. -/
theorem toLin'_adjMatrix_zmodHypercubeGraph_comp_permZModCubeLin {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    ((zmodHypercubeGraph n).adjMatrix ℝ).toLin'.comp (permZModCubeLin σ).toLinearMap =
      (permZModCubeLin σ).toLinearMap.comp ((zmodHypercubeGraph n).adjMatrix ℝ).toLin' :=
  LinearMap.ext fun g ↦ adjMatrix_zmodHypercubeGraph_mulVec_permZModCubeLin σ g
/-- Pointwise commutation of `((zmodHypercubeGraph n).adjMatrix ℝ).toLin'` with
`permZModCubeLin σ`. -/
theorem toLin'_adjMatrix_zmodHypercubeGraph_permZModCubeLin {n : ℕ} (σ : Equiv.Perm (Fin n))
    (g : (Fin n → ZMod 2) → ℝ) :
    ((zmodHypercubeGraph n).adjMatrix ℝ).toLin' (permZModCubeLin σ g) =
      permZModCubeLin σ (((zmodHypercubeGraph n).adjMatrix ℝ).toLin' g) :=
  adjMatrix_zmodHypercubeGraph_mulVec_permZModCubeLin σ g
/-- `(zmodHypercubeGraph n).eigenspace θ` membership is preserved by `permZModCubeLin σ`. -/
theorem permZModCubeLin_mem_eigenspace_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (θ : ℝ)
    (g : (Fin n → ZMod 2) → ℝ) :
    permZModCubeLin σ g ∈ (zmodHypercubeGraph n).eigenspace θ ↔
      g ∈ (zmodHypercubeGraph n).eigenspace θ :=
  (permZModHypercubeIso σ⁻¹).mem_eigenspace_comp_iff θ g
/-- Every eigenspace `(zmodHypercubeGraph n).eigenspace θ` is invariant under `permZModCubeLin σ`.
-/
@[simp] theorem map_permZModCubeLin_eigenspace {n : ℕ} (σ : Equiv.Perm (Fin n)) (θ : ℝ) :
    ((zmodHypercubeGraph n).eigenspace θ).map (permZModCubeLin σ).toLinearMap =
      (zmodHypercubeGraph n).eigenspace θ := by
  ext g; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨fun ⟨f, hf, hfg⟩ ↦ hfg ▸ (permZModCubeLin_mem_eigenspace_iff σ θ f).mpr hf, fun hg ↦
    ⟨permZModCubeLin σ⁻¹ g, (permZModCubeLin_mem_eigenspace_iff σ⁻¹ θ g).mpr hg, ?_⟩⟩
  rw [← permZModCubeLin_mul_apply, mul_inv_cancel, permZModCubeLin_one, LinearEquiv.refl_apply]
/-- Linear automorphism of `(zmodHypercubeGraph n).eigenspace θ` induced by `permZModCubeLin σ`. -/
noncomputable def permZModCubeEigenspaceEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (θ : ℝ) :
    (zmodHypercubeGraph n).eigenspace θ ≃ₗ[ℝ] (zmodHypercubeGraph n).eigenspace θ :=
  (permZModHypercubeIso σ).eigenspaceLinearEquiv θ
@[simp, grind =] theorem permZModCubeEigenspaceEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (θ : ℝ)
    (g : (zmodHypercubeGraph n).eigenspace θ) :
    (permZModCubeEigenspaceEquiv σ θ g : (Fin n → ZMod 2) → ℝ) = permZModCubeLin σ g.1 :=
  funext fun v ↦ (permZModHypercubeIso σ).eigenspaceLinearEquiv_apply θ g v
end VertexSpaceAndSymmetry

/-! ### 3. Walsh Characters $E_u$, Weight Subspaces $V_{n-2k}$, and Eigenspace Decomposition -/

section ZModDotAndSign
/-- The $\mathbb{Z}_2$-valued dot product $u \cdot v = \sum_{i=1}^n u_i v_i$ on $\mathbb{Z}_2^n$.
-/
def zmodDot {n : ℕ} (u v : Fin n → ZMod 2) : ZMod 2 := ∑ i, u i * v i
theorem zmodDot_def {n : ℕ} (u v : Fin n → ZMod 2) : zmodDot u v = ∑ i, u i * v i := rfl
/-- Symmetry of `zmodDot`. -/
theorem zmodDot_comm {n : ℕ} (u v : Fin n → ZMod 2) : zmodDot u v = zmodDot v u :=
  Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (v i)
/-- Left additivity of `zmodDot`. -/
theorem zmodDot_add_left {n : ℕ} (u₁ u₂ v : Fin n → ZMod 2) :
    zmodDot (u₁ + u₂) v = zmodDot u₁ v + zmodDot u₂ v := by
  simp only [zmodDot_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
/-- Right additivity of `zmodDot`. -/
theorem zmodDot_add_right {n : ℕ} (u v₁ v₂ : Fin n → ZMod 2) :
    zmodDot u (v₁ + v₂) = zmodDot u v₁ + zmodDot u v₂ := by
  simp only [zmodDot_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- Left scalar linearity of `zmodDot`. -/
theorem zmodDot_smul_left {n : ℕ} (c : ZMod 2) (u v : Fin n → ZMod 2) :
    zmodDot (c • u) v = c * zmodDot u v := by
  simp only [zmodDot_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
/-- Right scalar linearity of `zmodDot`. -/
theorem zmodDot_smul_right {n : ℕ} (c : ZMod 2) (u v : Fin n → ZMod 2) :
    zmodDot u (c • v) = c * zmodDot u v := by rw [zmodDot_comm, zmodDot_smul_left, zmodDot_comm]
@[simp, grind =] theorem zmodDot_zero_left {n : ℕ} (v : Fin n → ZMod 2) : zmodDot 0 v = 0 := by
  simp [zmodDot_def]
@[simp, grind =] theorem zmodDot_zero_right {n : ℕ} (u : Fin n → ZMod 2) : zmodDot u 0 = 0 := by
  simp [zmodDot_def]
@[simp, grind =] theorem zmodDot_zeroZModVertex_right {n : ℕ} (u : Fin n → ZMod 2) :
    zmodDot u (zeroZModVertex n) = 0 := by simp [zmodDot_def]
/-- Taking the $\mathbb{Z}_2$-dot product with $\mathbb{1}_n$ computes $\omega(u) \bmod 2$. -/
@[simp, grind =] theorem zmodDot_allOnes_right {n : ℕ} (u : Fin n → ZMod 2) :
    zmodDot u (allOnesZModVertex n) = (zmodHammingWeight u : ZMod 2) := by
  rw [zmodDot_def, zmodHammingWeight_eq_card_ones, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [allOnesZModVertex_apply, mul_one, Nat.cast_one, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ (zmod_two_eq_if_eq_one (u i)).symm
/-- $\mathbb{Z}_2$-dot product with a single-coordinate vector `Pi.single i a` on the right. -/
@[simp, grind =] theorem zmodDot_single_right {n : ℕ} (u : Fin n → ZMod 2) (i : Fin n)
    (a : ZMod 2) : zmodDot u (Pi.single i a) = u i * a := by
  rw [zmodDot_def, Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [Pi.single_eq_of_ne hj]
/-- `zmodDot` is invariant under simultaneous coordinate permutations. -/
@[simp, grind =] theorem zmodDot_permZModCube {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u v : Fin n → ZMod 2) : zmodDot (permZModCube σ u) (permZModCube σ v) = zmodDot u v := by
  simp only [zmodDot_def, permZModCube_apply]; exact Equiv.sum_comp σ⁻¹ fun i ↦ u i * v i
/-- Adjoint identity for `zmodDot` under `permZModCube`. -/
theorem zmodDot_permZModCube_right {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n → ZMod 2) :
    zmodDot u (permZModCube σ⁻¹ v) = zmodDot (permZModCube σ u) v := by
  rw [← zmodDot_permZModCube σ u (permZModCube σ⁻¹ v), permZModCube_self_inv]
/-- The multiplicative character $(-1)^x : \mathbb{Z}_2 \to \mathbb{R}$ (`0 ↦ 1`, `1 ↦ -1`). -/
def zmodSign (x : ZMod 2) : ℝ := (-1 : ℝ) ^ x.val
theorem zmodSign_def (x : ZMod 2) : zmodSign x = (-1 : ℝ) ^ x.val := rfl
@[simp, grind =] theorem zmodSign_zero : zmodSign 0 = 1 := by simp [zmodSign_def]
@[simp, grind =] theorem zmodSign_one : zmodSign 1 = -1 := by
  rw [zmodSign_def, show (1 : ZMod 2).val = 1 from rfl]; norm_num
/-- Character homomorphism law `zmodSign (x + y) = zmodSign x * zmodSign y`. -/
theorem zmodSign_add (x y : ZMod 2) : zmodSign (x + y) = zmodSign x * zmodSign y := by
  rcases eq_or_ne x 0 with rfl | hx <;> rcases eq_or_ne y 0 with rfl | hy
  · simp
  · simp [zmod_two_ne_zero_iff.mp hy]
  · simp [zmod_two_ne_zero_iff.mp hx]
  · rw [zmod_two_ne_zero_iff.mp hx, zmod_two_ne_zero_iff.mp hy, zmod_two_add_self]; simp
@[simp, grind =] theorem zmodSign_natCast (k : ℕ) : zmodSign (k : ZMod 2) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, zmodSign_add, ih, zmodSign_one, pow_succ]
@[simp, grind =] theorem zmodSign_mul_self (x : ZMod 2) : zmodSign x * zmodSign x = 1 := by
  rw [← zmodSign_add, zmod_two_add_self, zmodSign_zero]
private lemma zmodSign_eq_one_sub_two_ite (x : ZMod 2) :
    zmodSign x = 1 - 2 * if x = 1 then (1 : ℝ) else 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [show (0 : ZMod 2) ≠ 1 from nofun]
  · rw [zmod_two_ne_zero_iff.mp hx]; norm_num
end ZModDotAndSign

section WalshBasisAndSpectrum
/-- The Walsh character vector $E_u \in \mathbb{R}^{\mathbb{Z}_2^n}$ with
$(E_u)_v = (-1)^{u \cdot v}$. -/
def hypercubeWalshVec {n : ℕ} (u : Fin n → ZMod 2) : (Fin n → ZMod 2) → ℝ :=
  fun v ↦ zmodSign (zmodDot u v)
theorem hypercubeWalshVec_def {n : ℕ} (u : Fin n → ZMod 2) :
    hypercubeWalshVec u = fun v ↦ zmodSign (zmodDot u v) := rfl
@[simp, grind =] theorem hypercubeWalshVec_apply {n : ℕ} (u v : Fin n → ZMod 2) :
    hypercubeWalshVec u v = zmodSign (zmodDot u v) := rfl
/-- Symmetry $(E_u)_v = (E_v)_u$ of Walsh character coordinates. -/
theorem hypercubeWalshVec_symm {n : ℕ} (u v : Fin n → ZMod 2) :
    hypercubeWalshVec u v = hypercubeWalshVec v u := by
  rw [hypercubeWalshVec_apply, hypercubeWalshVec_apply, zmodDot_comm]
@[grind =] theorem hypercubeWalshVec_zeroZModVertex {n : ℕ} (u : Fin n → ZMod 2) :
    hypercubeWalshVec u (zeroZModVertex n) = 1 := by simp
@[grind =] theorem hypercubeWalshVec_allOnesZModVertex {n : ℕ} (u : Fin n → ZMod 2) :
    hypercubeWalshVec u (allOnesZModVertex n) = (-1 : ℝ) ^ zmodHammingWeight u := by simp
/-- Every Walsh character vector $E_u$ is nonzero. -/
theorem hypercubeWalshVec_ne_zero {n : ℕ} (u : Fin n → ZMod 2) : hypercubeWalshVec u ≠ 0 := by
  intro h; have h0 := congrFun h (zeroZModVertex n); simp at h0
/-- $S_n$-equivariance of Walsh characters: $\sigma(E_u) = E_{\sigma(u)}$. -/
@[simp, grind =] theorem permZModCubeLin_hypercubeWalshVec {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n → ZMod 2) :
    permZModCubeLin σ (hypercubeWalshVec u) = hypercubeWalshVec (permZModCube σ u) := by
  ext v; simp [zmodDot_permZModCube_right]
/-- The weight-$k$ Walsh subspace
$V_{n-2k} = \mathrm{span}_{\mathbb{R}}\{E_u : u \in \mathbb{Z}_2^n,\, \omega(u) = k\}$. -/
noncomputable def hypercubeWeightSpace (n k : ℕ) : Submodule ℝ ((Fin n → ZMod 2) → ℝ) :=
  Submodule.span ℝ {hypercubeWalshVec u | (u : Fin n → ZMod 2) (_ : zmodHammingWeight u = k)}
theorem hypercubeWeightSpace_def (n k : ℕ) :
    hypercubeWeightSpace n k = Submodule.span ℝ
      {hypercubeWalshVec u | (u : Fin n → ZMod 2) (_ : zmodHammingWeight u = k)} := rfl
/-- Every Walsh vector $E_u$ with $\omega(u) = k$ belongs to `hypercubeWeightSpace n k`. -/
theorem hypercubeWalshVec_mem_hypercubeWeightSpace {n k : ℕ} {u : Fin n → ZMod 2}
    (hu : zmodHammingWeight u = k) : hypercubeWalshVec u ∈ hypercubeWeightSpace n k :=
  Submodule.subset_span ⟨u, hu, rfl⟩
private lemma sum_zmodSign_zmodDot {n : ℕ} (w : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, zmodSign (zmodDot w x) = if w = 0 then (2 : ℝ) ^ n else 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · simp only [hw, ↓reduceIte]
    obtain ⟨i, hwi⟩ := Function.ne_iff.mp hw
    have hwi1 : w i = 1 := zmod_two_ne_zero_iff.mp hwi
    have hbij : Function.Bijective (fun x : Fin n → ZMod 2 ↦ x + Pi.single i 1) :=
      Function.Involutive.bijective fun x ↦ by
        ext j; by_cases hj : j = i <;> simp [hj, add_assoc, zmod_two_add_self]
    set S : ℝ := ∑ x : Fin n → ZMod 2, zmodSign (zmodDot w x)
    have hshift : S = -S := by
      calc
        S = ∑ x : Fin n → ZMod 2, zmodSign (zmodDot w (x + Pi.single i 1)) :=
            (Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl).symm
        _ = ∑ x : Fin n → ZMod 2, -zmodSign (zmodDot w x) := Finset.sum_congr rfl fun x _ ↦ by
            rw [zmodDot_add_right, zmodSign_add, zmodDot_single_right, hwi1, one_mul,
              zmodSign_one, mul_neg_one]
        _ = -S := by simp [S, Finset.sum_neg_distrib]
    linarith
/-- **Walsh character orthogonality**: $(E_u, E_v) = 2^n$ if $u = v$ and $0$ otherwise. -/
@[simp, grind =] theorem dotProduct_hypercubeWalshVec {n : ℕ} (u v : Fin n → ZMod 2) :
    dotProduct (hypercubeWalshVec u) (hypercubeWalshVec v) =
      if u = v then (2 : ℝ) ^ n else 0 := by
  have hsum : dotProduct (hypercubeWalshVec u) (hypercubeWalshVec v) =
      ∑ x : Fin n → ZMod 2, zmodSign (zmodDot (u + v) x) := by
    simp only [dotProduct, hypercubeWalshVec_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [zmodDot_add_left, zmodSign_add]
  have huv : u + v = 0 ↔ u = v := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply, zmod_two_add_eq_zero_iff]
  rw [hsum, sum_zmodSign_zmodDot]; simp [huv]
/-- The family of Walsh characters $\{E_u\}_{u \in \mathbb{Z}_2^n}$ is linearly independent. -/
theorem linearIndependent_hypercubeWalshVec (n : ℕ) :
    LinearIndependent ℝ (hypercubeWalshVec (n := n)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc v
  have hdot :
      dotProduct (∑ u : Fin n → ZMod 2, c u • hypercubeWalshVec u) (hypercubeWalshVec v) = 0 := by
    rw [hc, zero_dotProduct]
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_hypercubeWalshVec, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right (by positivity)
/-- Walsh–Hadamard expansion of an arbitrary vertex function $f \in \mathbb{R}^{\mathbb{Z}_2^n}$. -/
theorem eq_sum_hypercubeWalshVec {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    f = ∑ u : Fin n → ZMod 2,
      (((2 : ℝ) ^ n)⁻¹ * dotProduct f (hypercubeWalshVec u)) • hypercubeWalshVec u := by
  ext x; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, dotProduct]
  calc
    f x = ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod 2, f y * if y = x then (2 : ℝ) ^ n else 0 := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [mul_comm (f x), inv_mul_cancel_left₀ (by positivity)]
    _ = ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod 2,
          f y * dotProduct (hypercubeWalshVec y) (hypercubeWalshVec x) := by
        simp only [dotProduct_hypercubeWalshVec]
    _ = ∑ u : Fin n → ZMod 2,
          ((2 : ℝ) ^ n)⁻¹ * (∑ y : Fin n → ZMod 2, f y * hypercubeWalshVec u y) *
            hypercubeWalshVec u x := by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [hypercubeWalshVec_symm y u, hypercubeWalshVec_symm x u]; ring
/-- The orthogonal Walsh basis $\{E_u\}_{u \in \mathbb{Z}_2^n}$ of
$V = \mathbb{R}^{\mathbb{Z}_2^n}$. -/
noncomputable def hypercubeWalshBasis (n : ℕ) :
    Module.Basis (Fin n → ZMod 2) ℝ ((Fin n → ZMod 2) → ℝ) :=
  Module.Basis.mk (linearIndependent_hypercubeWalshVec n) fun f _ ↦ by
    rw [eq_sum_hypercubeWalshVec f]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
@[simp, grind =] theorem hypercubeWalshBasis_apply (n : ℕ) (u : Fin n → ZMod 2) :
    hypercubeWalshBasis n u = hypercubeWalshVec u := Module.Basis.mk_apply _ _ u
/-- Coordinate functional of `hypercubeWalshBasis n` via `dotProduct` with `hypercubeWalshVec u`. -/
theorem hypercubeWalshBasis_repr_apply {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (u : Fin n → ZMod 2) :
    (hypercubeWalshBasis n).repr f u = ((2 : ℝ) ^ n)⁻¹ * dotProduct f (hypercubeWalshVec u) := by
  rw [← Module.Basis.equivFun_apply]; conv_lhs => rw [eq_sum_hypercubeWalshVec f]
  simp only [map_sum, map_smul, ← hypercubeWalshBasis_apply, Module.Basis.equivFun_self,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
/-- **Walsh eigenvector equation**: $A_{Q_n} E_u = (n - 2\omega(u)) E_u$. -/
theorem adjMatrix_zmodHypercubeGraph_mulVec_walshVec {n : ℕ} (u : Fin n → ZMod 2) :
    ((zmodHypercubeGraph n).adjMatrix ℝ).mulVec (hypercubeWalshVec u) =
      ((n : ℝ) - 2 * (zmodHammingWeight u : ℝ)) • hypercubeWalshVec u := by
  ext w
  rw [adjMatrix_mulVec_apply, neighborFinset_zmodHypercubeGraph_eq_image,
    Finset.sum_image fun _ _ _ _ h ↦ add_single_one_injective w h]
  have hstep (i : Fin n) :
      hypercubeWalshVec u (w + Pi.single i 1) = zmodSign (u i) * hypercubeWalshVec u w := by
    simp only [hypercubeWalshVec_apply, zmodDot_add_right, zmodSign_add, zmodDot_single_right,
      mul_one, mul_comm]
  simp_rw [hstep, ← Finset.sum_mul, Pi.smul_apply, smul_eq_mul]; congr 1
  simp_rw [zmodSign_eq_one_sub_two_ite]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  simp [zmodHammingWeight_eq_card_ones]
/-- Every Walsh character $E_u$ is an eigenvector of `((zmodHypercubeGraph n).adjMatrix ℝ).toLin'`
with eigenvalue $n - 2\omega(u)$. -/
theorem hasEigenvector_adjMatrix_zmodHypercubeGraph_walshVec {n : ℕ} (u : Fin n → ZMod 2) :
    Module.End.HasEigenvector ((zmodHypercubeGraph n).adjMatrix ℝ).toLin'
      ((n : ℝ) - 2 * (zmodHammingWeight u : ℝ)) (hypercubeWalshVec u) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨adjMatrix_zmodHypercubeGraph_mulVec_walshVec u, hypercubeWalshVec_ne_zero u⟩
/-- Every Walsh character $E_u$ belongs to
`(zmodHypercubeGraph n).eigenspace ((n : ℝ) - 2 * (zmodHammingWeight u : ℝ))`. -/
theorem hypercubeWalshVec_mem_eigenspace {n : ℕ} (u : Fin n → ZMod 2) :
    hypercubeWalshVec u ∈
      (zmodHypercubeGraph n).eigenspace ((n : ℝ) - 2 * (zmodHammingWeight u : ℝ)) := by
  rw [mem_eigenspace_iff]; exact adjMatrix_zmodHypercubeGraph_mulVec_walshVec u
/-- **Eigenspace identification for $Q_n$**: for any $n, k \in \mathbb{N}$, the
$(n - 2k)$-eigenspace of `zmodHypercubeGraph n` equals `hypercubeWeightSpace n k` (both vanishing
when $k > n$). -/
theorem eigenspace_zmodHypercubeGraph_eq (n k : ℕ) :
    (zmodHypercubeGraph n).eigenspace ((n : ℝ) - 2 * (k : ℝ)) = hypercubeWeightSpace n k := by
  refine le_antisymm ?_ ?_
  · intro f hf; rw [mem_eigenspace_iff] at hf
    let c : (Fin n → ZMod 2) → ℝ := fun u ↦ (hypercubeWalshBasis n).repr f u
    have hf_exp : f = ∑ u : Fin n → ZMod 2, c u • hypercubeWalshVec u := by
      simpa [c, hypercubeWalshBasis_apply] using ((hypercubeWalshBasis n).sum_repr f).symm
    have hvanish : ∀ u : Fin n → ZMod 2, zmodHammingWeight u ≠ k → c u = 0 := by
      intro u hu
      have hlin : ∑ w : Fin n → ZMod 2,
          (c w * (((n : ℝ) - 2 * (zmodHammingWeight w : ℝ)) - ((n : ℝ) - 2 * (k : ℝ)))) •
            hypercubeWalshVec w = 0 := by
        have h1 : ((zmodHypercubeGraph n).adjMatrix ℝ).toLin' f = ∑ w : Fin n → ZMod 2,
            (c w * ((n : ℝ) - 2 * (zmodHammingWeight w : ℝ))) • hypercubeWalshVec w := by
          conv_lhs => rw [hf_exp]
          simp only [map_sum, map_smul, Matrix.toLin'_apply,
            adjMatrix_zmodHypercubeGraph_mulVec_walshVec, smul_smul]
        have h2 : ((n : ℝ) - 2 * (k : ℝ)) • f = ∑ w : Fin n → ZMod 2,
            (c w * ((n : ℝ) - 2 * (k : ℝ))) • hypercubeWalshVec w := by
          conv_lhs => rw [hf_exp]
          simp only [Finset.smul_sum, smul_smul, mul_comm ((n : ℝ) - 2 * (k : ℝ))]
        have hsub : ((zmodHypercubeGraph n).adjMatrix ℝ).toLin' f -
            ((n : ℝ) - 2 * (k : ℝ)) • f = 0 := sub_eq_zero.mpr hf
        rw [h1, h2, ← Finset.sum_sub_distrib] at hsub
        exact (Finset.sum_congr rfl fun w _ ↦ by rw [← sub_smul, ← mul_sub]).trans hsub
      have hu0 := Fintype.linearIndependent_iff.mp (linearIndependent_hypercubeWalshVec n) _ hlin u
      exact (mul_eq_zero.mp hu0).resolve_right fun hdiff ↦
        hu (by exact_mod_cast (by linarith : (zmodHammingWeight u : ℝ) = (k : ℝ)))
    rw [hf_exp,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ zmodHammingWeight u = k),
      Finset.sum_eq_zero (s := Finset.univ.filter fun u ↦ ¬ zmodHammingWeight u = k) fun u hu ↦ by
        simp [hvanish u (Finset.mem_filter.mp hu).2],
      add_zero]
    exact Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ _
      (hypercubeWalshVec_mem_hypercubeWeightSpace (Finset.mem_filter.mp hu).2)
  · rw [hypercubeWeightSpace_def, Submodule.span_le]
    rintro _ ⟨u, rfl, rfl⟩; exact hypercubeWalshVec_mem_eigenspace u

/-! ### 4. $S_n$-Action on Weight Subspaces, $k$-Subsets, Multiplicities, and Charpoly -/

/-- Bijection between $\{u \in \mathbb{Z}_2^n : \omega(u) = k\}$ and $k$-element subsets of
`Fin n`, sending $u$ to $\{i : u_i = 1\}$. -/
def zmodWeightSliceEquivPowersetCard (n k : ℕ) :
    {u : Fin n → ZMod 2 // zmodHammingWeight u = k} ≃ {S : Finset (Fin n) // S.card = k} where
  toFun u := ⟨Finset.univ.filter fun i ↦ u.1 i = 1, by
    rw [← zmodHammingWeight_eq_card_ones]; exact u.2⟩
  invFun S := ⟨fun i ↦ if i ∈ S.1 then 1 else 0, by
    rw [zmodHammingWeight_eq_card_ones]
    have hfilter :
        (Finset.univ.filter fun i ↦ (if i ∈ S.1 then (1 : ZMod 2) else 0) = 1) = S.1 := by
      ext i; by_cases hi : i ∈ S.1 <;> simp [hi]
    rw [hfilter]; exact S.2⟩
  left_inv u := Subtype.ext <| funext fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact zmod_two_eq_if_eq_one (u.1 i)
  right_inv S := Subtype.ext <| by ext i; by_cases hi : i ∈ S.1 <;> simp [hi]
@[simp, grind =] theorem zmodWeightSliceEquivPowersetCard_apply_coe (n k : ℕ)
    (u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k}) :
    (zmodWeightSliceEquivPowersetCard n k u).1 = Finset.univ.filter fun i ↦ u.1 i = 1 := rfl
@[simp, grind =] theorem zmodWeightSliceEquivPowersetCard_symm_apply_coe (n k : ℕ)
    (S : {S : Finset (Fin n) // S.card = k}) (i : Fin n) :
    ((zmodWeightSliceEquivPowersetCard n k).symm S).1 i = if i ∈ S.1 then 1 else 0 := rfl
/-- Exact cardinality $\binom{n}{k}$ of $\{u \in \mathbb{Z}_2^n : \omega(u) = k\}$. -/
@[simp] theorem card_zmodWeightSlice (n k : ℕ) :
    Fintype.card {u : Fin n → ZMod 2 // zmodHammingWeight u = k} = n.choose k := by
  rw [Fintype.card_congr (zmodWeightSliceEquivPowersetCard n k)]
  let e : {S : Finset (Fin n) // S.card = k} ≃ ↑((Finset.univ : Finset (Fin n)).powersetCard k) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
/-- Basis $\{E_u\}_{\omega(u) = k}$ of `hypercubeWeightSpace n k`. -/
noncomputable def hypercubeWeightBasis (n k : ℕ) :
    Module.Basis {u : Fin n → ZMod 2 // zmodHammingWeight u = k} ℝ (hypercubeWeightSpace n k) :=
  (Module.Basis.span
    ((linearIndependent_hypercubeWalshVec n).comp Subtype.val Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℝ) (by ext f; simp)))
@[simp, grind =] theorem hypercubeWeightBasis_coe (n k : ℕ)
    (u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k}) :
    (hypercubeWeightBasis n k u : (Fin n → ZMod 2) → ℝ) = hypercubeWalshVec u.1 := by
  simp only [hypercubeWeightBasis, Module.Basis.map_apply, Module.Basis.span_apply]; rfl
/-- Dimension formula $\dim_{\mathbb{R}} V_{n-2k} = \binom{n}{k}$ for `hypercubeWeightSpace n k`
(valid for all $n, k \in \mathbb{N}$, vanishing when $k > n$). -/
@[simp] theorem finrank_hypercubeWeightSpace (n k : ℕ) :
    Module.finrank ℝ (hypercubeWeightSpace n k) = n.choose k := by
  rw [Module.finrank_eq_card_basis (hypercubeWeightBasis n k), card_zmodWeightSlice]
/-- **Eigenvalue multiplicity formula for $Q_n$**: for any $n, k \in \mathbb{N}$, the multiplicity
of $n - 2k$ in the adjacency spectrum of `zmodHypercubeGraph n` equals $\binom{n}{k}$. -/
@[simp] theorem eigenvalueMultiplicity_zmodHypercubeGraph (n k : ℕ) :
    (zmodHypercubeGraph n).eigenvalueMultiplicity ((n : ℝ) - 2 * (k : ℝ)) = n.choose k := by
  rw [← (zmodHypercubeGraph n).finrank_eigenspace_eq_eigenvalueMultiplicity,
    eigenspace_zmodHypercubeGraph_eq, finrank_hypercubeWeightSpace]
/-- $n - 2k \in (zmodHypercubeGraph n).spectrumMultiset$ iff $k \le n$. -/
theorem sub_two_mul_mem_spectrumMultiset_zmodHypercubeGraph_iff {n k : ℕ} :
    (n : ℝ) - 2 * (k : ℝ) ∈ (zmodHypercubeGraph n).spectrumMultiset ↔ k ≤ n := by
  rw [mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_zmodHypercubeGraph]
  exact ⟨fun h ↦ not_lt.mp fun hlt ↦ by rw [Nat.choose_eq_zero_of_lt hlt] at h; omega,
    Nat.choose_pos⟩
/-- Exact multiset decomposition of `(zmodHypercubeGraph n).spectrumMultiset`. -/
theorem spectrumMultiset_zmodHypercubeGraph (n : ℕ) :
    (zmodHypercubeGraph n).spectrumMultiset = (Finset.range (n + 1)).val.bind fun k ↦
      Multiset.replicate (n.choose k) ((n : ℝ) - 2 * (k : ℝ)) := by
  set M := (zmodHypercubeGraph n).spectrumMultiset
  set N := (Finset.range (n + 1)).val.bind fun k ↦
    Multiset.replicate (n.choose k) ((n : ℝ) - 2 * (k : ℝ))
  have hinj : Function.Injective fun k : ℕ ↦ (n : ℝ) - 2 * (k : ℝ) := fun k₁ k₂ h ↦ by
    exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  have hle : N ≤ M := by
    rw [Multiset.le_iff_count]; intro θ; rw [Multiset.count_bind]
    change (∑ j ∈ Finset.range (n + 1),
        Multiset.count θ (Multiset.replicate (n.choose j) ((n : ℝ) - 2 * (j : ℝ)))) ≤ M.count θ
    by_cases hθ : ∃ k ∈ Finset.range (n + 1), θ = (n : ℝ) - 2 * (k : ℝ)
    · obtain ⟨k, hk, rfl⟩ := hθ
      simp only [Multiset.count_replicate, hinj.eq_iff, Finset.sum_ite_eq', hk, ↓reduceIte]
      rw [count_spectrumMultiset_eq_eigenvalueMultiplicity,
        eigenvalueMultiplicity_zmodHypercubeGraph]
    · push Not at hθ
      rw [Finset.sum_eq_zero fun j hj ↦ by rw [Multiset.count_replicate]; simp [(hθ j hj).symm]]
      exact Nat.zero_le _
  have hcardN : N.card = 2 ^ n := by
    rw [Multiset.card_bind]
    change (∑ k ∈ Finset.range (n + 1),
        (Multiset.replicate (n.choose k) ((n : ℝ) - 2 * (k : ℝ))).card) = 2 ^ n
    simp only [Multiset.card_replicate]; exact Nat.sum_range_choose n
  have hcardM : M.card = 2 ^ n := by rw [card_spectrumMultiset, Fintype.card_pi]; simp
  exact (Multiset.eq_of_le_of_card_le hle (by omega)).symm
/-- **Full eigenvalue classification for $Q_n$**: $\theta \in
(zmodHypercubeGraph n).spectrumMultiset$ iff $\theta = n - 2k$ for some $k \le n$. -/
theorem mem_spectrumMultiset_zmodHypercubeGraph_iff {n : ℕ} {θ : ℝ} :
    θ ∈ (zmodHypercubeGraph n).spectrumMultiset ↔ ∃ k ≤ n, θ = (n : ℝ) - 2 * (k : ℝ) := by
  rw [spectrumMultiset_zmodHypercubeGraph, Multiset.mem_bind]
  simp only [Finset.mem_val, Finset.mem_range, Nat.lt_succ_iff, Multiset.mem_replicate]
  exact ⟨fun ⟨k, hk, _, hθ⟩ ↦ ⟨k, hk, hθ⟩, fun ⟨k, hk, hθ⟩ ↦ ⟨k, hk, (Nat.choose_pos hk).ne', hθ⟩⟩
/-- **Characteristic polynomial of $Q_n$**:
$\chi(A_{Q_n}) = \prod_{k=0}^n (X - (n - 2k))^{\binom{n}{k}}$. -/
theorem charpoly_adjMatrix_zmodHypercubeGraph (n : ℕ) :
    ((zmodHypercubeGraph n).adjMatrix ℝ).charpoly = ∏ k ∈ Finset.range (n + 1),
      (Polynomial.X - Polynomial.C ((n : ℝ) - 2 * (k : ℝ))) ^ (n.choose k) := by
  have hprod : ((zmodHypercubeGraph n).adjMatrix ℝ).charpoly =
      (((zmodHypercubeGraph n).spectrumMultiset).map fun θ ↦
        Polynomial.X - Polynomial.C θ).prod := by
    rw [charpoly_adjMatrix_real_eq_prod, spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map]
    rfl
  rw [hprod, spectrumMultiset_zmodHypercubeGraph, Multiset.map_bind, Finset.prod_eq_multiset_prod,
    Multiset.prod_bind]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun k _ ↦ by rw [Multiset.map_replicate, Multiset.prod_replicate])
/-- Permutation of $\{u \in \mathbb{Z}_2^n : \omega(u) = k\}$ induced by `permZModCube σ`. -/
def permZModWeightSlice {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    {u : Fin n → ZMod 2 // zmodHammingWeight u = k} ≃
      {u : Fin n → ZMod 2 // zmodHammingWeight u = k} where
  toFun u := ⟨permZModCube σ u.1, by simp [u.2]⟩
  invFun u := ⟨permZModCube σ⁻¹ u.1, by simp [u.2]⟩
  left_inv u := Subtype.ext (permZModCube_inv_self σ u.1)
  right_inv u := Subtype.ext (permZModCube_self_inv σ u.1)
@[simp, grind =] theorem permZModWeightSlice_apply_coe {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k}) :
    (permZModWeightSlice σ u).1 = permZModCube σ u.1 := rfl
@[simp, grind =] theorem permZModWeightSlice_symm {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permZModWeightSlice (k := k) σ).symm = permZModWeightSlice σ⁻¹ := rfl
/-- `permZModCubeLin σ` permutes the weight-`k` Walsh basis elements via `permZModWeightSlice σ`. -/
theorem permZModCubeLin_hypercubeWeightBasis {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k}) :
    permZModCubeLin σ (hypercubeWeightBasis n k u) =
      hypercubeWeightBasis n k (permZModWeightSlice σ u) := by simp
@[simp] theorem permZModCubeLin_mem_hypercubeWeightSpace_iff {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (g : (Fin n → ZMod 2) → ℝ) :
    permZModCubeLin σ g ∈ hypercubeWeightSpace n k ↔ g ∈ hypercubeWeightSpace n k := by
  rw [← eigenspace_zmodHypercubeGraph_eq, permZModCubeLin_mem_eigenspace_iff]
/-- Linear automorphism of `hypercubeWeightSpace n k` induced by `permZModCubeLin σ`. -/
noncomputable def permHypercubeWeightSpaceLin {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    hypercubeWeightSpace n k ≃ₗ[ℝ] hypercubeWeightSpace n k where
  toFun x := ⟨permZModCubeLin σ x.1, (permZModCubeLin_mem_hypercubeWeightSpace_iff σ x.1).mpr x.2⟩
  invFun x := ⟨permZModCubeLin σ⁻¹ x.1,
    (permZModCubeLin_mem_hypercubeWeightSpace_iff σ⁻¹ x.1).mpr x.2⟩
  map_add' x y := Subtype.ext (map_add (permZModCubeLin σ) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (permZModCubeLin σ) r x.1)
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [← permZModCubeLin_mul_apply, inv_mul_cancel, permZModCubeLin_one, LinearEquiv.refl_apply]
  right_inv x := Subtype.ext <| by
    dsimp only
    rw [← permZModCubeLin_mul_apply, mul_inv_cancel, permZModCubeLin_one, LinearEquiv.refl_apply]
@[simp, grind =] theorem permHypercubeWeightSpaceLin_apply_coe {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (x : hypercubeWeightSpace n k) :
    (permHypercubeWeightSpaceLin σ x : (Fin n → ZMod 2) → ℝ) = permZModCubeLin σ x.1 := rfl
@[simp, grind =] theorem permHypercubeWeightSpaceLin_basis {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k}) :
    permHypercubeWeightSpaceLin σ (hypercubeWeightBasis n k u) =
      hypercubeWeightBasis n k (permZModWeightSlice σ u) :=
  Subtype.ext (permZModCubeLin_hypercubeWeightBasis σ u)
/-- Permutation action of $S_n$ on $k$-element subsets of `Fin n` via `Finset.map σ.toEmbedding`. -/
def permPowersetCard {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    {S : Finset (Fin n) // S.card = k} ≃ {S : Finset (Fin n) // S.card = k} where
  toFun S := ⟨S.1.map σ.toEmbedding, by simp [S.2]⟩
  invFun S := ⟨S.1.map σ⁻¹.toEmbedding, by simp [S.2]⟩
  left_inv S := Subtype.ext <| by ext i; simp [Equiv.Perm.inv_def]
  right_inv S := Subtype.ext <| by ext i; simp [Equiv.Perm.inv_def]
@[simp, grind =] theorem permPowersetCard_apply_coe {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (S : {S : Finset (Fin n) // S.card = k}) :
    (permPowersetCard σ S).1 = S.1.map σ.toEmbedding := rfl
@[simp, grind =] theorem permPowersetCard_symm {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permPowersetCard (k := k) σ).symm = permPowersetCard σ⁻¹ := rfl
/-- **$S_n$-equivariance of `zmodWeightSliceEquivPowersetCard`**: permuting coordinates via
`permZModCube σ` intertwines with mapping $k$-subsets via `Finset.map σ.toEmbedding`. -/
theorem zmodWeightSliceEquivPowersetCard_perm {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k}) :
    zmodWeightSliceEquivPowersetCard n k (permZModWeightSlice σ u) =
      permPowersetCard σ (zmodWeightSliceEquivPowersetCard n k u) := by
  apply Subtype.ext
  rw [zmodWeightSliceEquivPowersetCard_apply_coe, permPowersetCard_apply_coe,
    zmodWeightSliceEquivPowersetCard_apply_coe]
  ext i; rw [Finset.mem_filter, Finset.mem_map]
  simp only [Finset.mem_univ, true_and, permZModWeightSlice_apply_coe, permZModCube_apply,
    Equiv.coe_toEmbedding, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨σ⁻¹ i, h, σ.apply_symm_apply i⟩, fun ⟨j, hj, hσj⟩ ↦ by subst hσj; simpa using hj⟩
/-- Induced $S_n$-permutation linear automorphism on `({S : Finset (Fin n) // S.card = k} → ℝ)`. -/
def permPowersetCardLin {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    ({S : Finset (Fin n) // S.card = k} → ℝ) ≃ₗ[ℝ] ({S : Finset (Fin n) // S.card = k} → ℝ) where
  toFun h S := h (permPowersetCard σ⁻¹ S)
  invFun h S := h (permPowersetCard σ S)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv h := funext fun S ↦ by
    change h (permPowersetCard σ⁻¹ (permPowersetCard σ S)) = h S
    rw [← permPowersetCard_symm, Equiv.symm_apply_apply]
  right_inv h := funext fun S ↦ by
    change h (permPowersetCard σ (permPowersetCard σ⁻¹ S)) = h S
    rw [← permPowersetCard_symm, Equiv.apply_symm_apply]
@[simp, grind =] theorem permPowersetCardLin_apply {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (h : {S : Finset (Fin n) // S.card = k} → ℝ) (S : {S : Finset (Fin n) // S.card = k}) :
    permPowersetCardLin σ h S = h (permPowersetCard σ⁻¹ S) := rfl
@[simp, grind =] theorem permPowersetCardLin_single {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (S : {S : Finset (Fin n) // S.card = k}) (c : ℝ) :
    permPowersetCardLin σ (Pi.single S c) = Pi.single (permPowersetCard σ S) c := by
  ext T; simp only [permPowersetCardLin_apply, Pi.single_apply]
  refine if_ctx_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [← h, ← permPowersetCard_symm, Equiv.apply_symm_apply]
  · rw [h, ← permPowersetCard_symm, Equiv.symm_apply_apply]
/-- **$S_n$-equivariant linear isomorphism** identifying `hypercubeWeightSpace n k` with the
permutation module `({S : Finset (Fin n) // S.card = k} → ℝ)` on $k$-subsets of `Fin n`. -/
noncomputable def hypercubeWeightSpaceEquivPowersetCard (n k : ℕ) :
    hypercubeWeightSpace n k ≃ₗ[ℝ] ({S : Finset (Fin n) // S.card = k} → ℝ) :=
  ((hypercubeWeightBasis n k).reindex (zmodWeightSliceEquivPowersetCard n k)).equivFun
@[simp] theorem hypercubeWeightSpaceEquivPowersetCard_basis (n k : ℕ)
    (u : {u : Fin n → ZMod 2 // zmodHammingWeight u = k}) :
    hypercubeWeightSpaceEquivPowersetCard n k (hypercubeWeightBasis n k u) =
      Pi.single (zmodWeightSliceEquivPowersetCard n k u) 1 := by
  ext S; simp only [hypercubeWeightSpaceEquivPowersetCard, Module.Basis.equivFun_apply]
  conv_lhs =>
    rw [show hypercubeWeightBasis n k u =
        ((hypercubeWeightBasis n k).reindex (zmodWeightSliceEquivPowersetCard n k))
          (zmodWeightSliceEquivPowersetCard n k u) by simp]
  simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
/-- **$S_n$-equivariance of `hypercubeWeightSpaceEquivPowersetCard`**: intertwines
`permHypercubeWeightSpaceLin σ` on $V_{n-2k}$ with `permPowersetCardLin σ` on $k$-subsets. -/
theorem hypercubeWeightSpaceEquivPowersetCard_perm {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (x : hypercubeWeightSpace n k) :
    hypercubeWeightSpaceEquivPowersetCard n k (permHypercubeWeightSpaceLin σ x) =
      permPowersetCardLin σ (hypercubeWeightSpaceEquivPowersetCard n k x) := by
  have hlin : (hypercubeWeightSpaceEquivPowersetCard n k).toLinearMap.comp
      (permHypercubeWeightSpaceLin σ).toLinearMap =
    (permPowersetCardLin σ).toLinearMap.comp
      (hypercubeWeightSpaceEquivPowersetCard n k).toLinearMap :=
    (hypercubeWeightBasis n k).ext fun u ↦ by simp [zmodWeightSliceEquivPowersetCard_perm]
  exact congr($hlin x)
end WalshBasisAndSpectrum

end Papers.arxiv_2608_27887
