module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Locally bipartite
   subgraphs via multicolor Ramsey numbers", arXiv:2608.02522v2, https://arxiv.org/abs/2608.02522v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPartition.MultiwayPartition
public import Papers.arxiv_2608_02522.Defs

import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Strict Vector Chromatic Number and $\chi$-Amenability

This module establishes the $\chi$-amenability of the strict vector chromatic number
$\overline{\vartheta}$, formalized in Lean with standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), using the Marcus–Spielman–Srivastava multiway isotropic
spectral partition theorem (`Matrix.marcusSpielmanSrivastava_isotropic_partition`).

Specifically:
- **Sandwich evaluations and union submultiplicativity**:
  exact values of `strictVectorChromaticNumber` on edgeless and complete graphs, the Lovász
  sandwich bounds $\omega(G) \le \overline{\vartheta}(G) \le \chi(G)$, and union submultiplicativity
  $\overline{\vartheta}(G_1 \cup G_2) \le \overline{\vartheta}(G_1)\overline{\vartheta}(G_2)$ via
  complement strong-product duality $\overline{\vartheta}(G) = \vartheta(\overline{G})$.
- **Marcus–Spielman–Srivastava finite-coordinate and correlation-block partitioning**
  (via `Matrix.marcusSpielmanSrivastava_isotropic_partition`): the real finite-coordinate isotropic
  partition theorem `marcus_spielman_srivastava_partition` and the unit-diagonal
  positive-semidefinite zero-masked principal-block partition lemma
  `exists_principal_partition_opNorm_le`.
- **Partition edge-deletion certificate and $\chi$-amenability of $\overline{\vartheta}$**:
  the spanning partition-deleted graph `partitionDeletedGraph`, the semidefinite certificate
  `partitionCertificateMatrix` (proved feasible from any bounded-norm block partition), the
  subgraph chromatic-control bounds
  `exists_spanning_strictVectorChromaticNumber_chi_bound` and
  `exists_subgraph_strictVectorChromaticNumber_chi_bound`, and
  `isChiAmenable_strictVectorChromaticNumber`.

## Main declarations

- **Sandwich bounds and union submultiplicativity**:
  `strictVectorChromaticNumber_bot`, `strictVectorChromaticNumber_top`,
  `cliqueNum_le_strictVectorChromaticNumber`, `strictVectorChromaticNumber_le_chromaticNumber`,
  `strictVectorChromaticNumber_sup_le_mul`, `strictVectorChromaticNumber_iSup_fin_le_prod`.
- **Spectral partitioning of isotropic families and unit-diagonal PSD matrices**:
  `marcus_spielman_srivastava_partition`, `exists_principal_partition_opNorm_le`.
- **Partition edge-deletion certificate and $\chi$-amenability**:
  `partitionDeletedGraph`, `partitionCertificateMatrix`,
  `quarter_dotProduct_le_partitionCertificateMatrix`,
  `partitionCertificateMatrix_mem_strictVectorMatrixSet`,
  `exists_spanning_strictVectorChromaticNumber_quarter_chi_bound`,
  `exists_spanning_strictVectorChromaticNumber_chi_bound`,
  `exists_subgraph_strictVectorChromaticNumber_chi_bound`,
  `isChiAmenable_strictVectorChromaticNumber`.

## Source correspondence

Corresponds to Section 4.2 of `general.tex` (lines 699–779):
- Lines 703–712 (`\label{def:vartheta}` and union submultiplicativity):
  `strictVectorChromaticNumber_sup_le_mul`.
- Lines 722–728 (`\label{thm:spielman}`): `marcus_spielman_srivastava_partition`.
- Lines 732–751 (`\label{lem:matrixpartition}`): `exists_principal_partition_opNorm_le`.
- Lines 716–718 and 755–778 (`\label{lem:vartheta}` and display `(7)`):
  `partitionDeletedGraph`, `partitionCertificateMatrix`,
  `quarter_dotProduct_le_partitionCertificateMatrix`,
  `partitionCertificateMatrix_mem_strictVectorMatrixSet`,
  `exists_spanning_strictVectorChromaticNumber_chi_bound`,
  `exists_subgraph_strictVectorChromaticNumber_chi_bound`, and
  `isChiAmenable_strictVectorChromaticNumber` (completing `\label{thm:amenable}` for
  $\overline{\vartheta}$).
-/

public section

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker SimpleGraph

namespace Papers.arxiv_2608_02522

universe u

/-! ### 1. Sandwich Bounds and Union Submultiplicativity of $\overline{\vartheta}$ -/

section UnionSubmultiplicativity

/-- On any nonempty finite vertex type, the edgeless graph `⊥` has
`strictVectorChromaticNumber (⊥ : SimpleGraph V) = 1`. -/
@[simp]
theorem strictVectorChromaticNumber_bot {V : Type*} [Fintype V] [Nonempty V] :
    strictVectorChromaticNumber (⊥ : SimpleGraph V) = 1 := by
  rw [strictVectorChromaticNumber_eq_lovaszTheta_compl, compl_bot, SimpleGraph.lovaszTheta_top]

/-- On any finite vertex type, the complete graph `⊤` has
`strictVectorChromaticNumber (⊤ : SimpleGraph V) = Fintype.card V`. -/
@[simp]
theorem strictVectorChromaticNumber_top {V : Type*} [Fintype V] :
    strictVectorChromaticNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  by_cases hV : IsEmpty V
  · rw [strictVectorChromaticNumber_eq_zero_of_isEmpty, Fintype.card_eq_zero]
    exact Nat.cast_zero.symm
  · have : Nonempty V := not_isEmpty_iff.mp hV
    rw [strictVectorChromaticNumber_eq_lovaszTheta_compl, compl_top, SimpleGraph.lovaszTheta_bot]

/-- **Clique lower bound**: on any nonempty finite simple graph `G`,
`(G.cliqueNum : ℝ) ≤ strictVectorChromaticNumber G`. -/
theorem cliqueNum_le_strictVectorChromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (G.cliqueNum : ℝ) ≤ strictVectorChromaticNumber G := by
  rw [strictVectorChromaticNumber_eq_lovaszTheta_compl]
  exact G.cliqueNum_le_lovaszTheta_compl

/-- **Chromatic upper bound**: on any nonempty finite simple graph `G`,
`strictVectorChromaticNumber G ≤ (G.chromaticNumber.toNat : ℝ)`. -/
theorem strictVectorChromaticNumber_le_chromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    strictVectorChromaticNumber G ≤ (G.chromaticNumber.toNat : ℝ) := by
  rw [strictVectorChromaticNumber_eq_lovaszTheta_compl]
  exact G.lovaszTheta_compl_le_chromaticNumber

/-- Concrete verification on `K_3`: `strictVectorChromaticNumber (⊤ : SimpleGraph (Fin 3)) = 3`. -/
theorem strictVectorChromaticNumber_top_fin_three :
    strictVectorChromaticNumber (⊤ : SimpleGraph (Fin 3)) = 3 := by
  simp

private lemma diagLift_apply {V : Type*} [Fintype V] [DecidableEq V] (B : Matrix V V ℝ)
    (p q : V × V) :
    (let P : Matrix V (V × V) ℝ := Matrix.of fun u r ↦ if r = (u, u) then 1 else 0
     (Pᴴ * B * P) p q) =
      if p.1 = p.2 ∧ q.1 = q.2 then B p.1 q.1 else 0 := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  let P : Matrix V (V × V) ℝ := Matrix.of fun u r ↦ if r = (u, u) then 1 else 0
  change (Pᴴ * B * P) (p₁, p₂) (q₁, q₂) = if p₁ = p₂ ∧ q₁ = q₂ then B p₁ q₁ else 0
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, Matrix.mul_apply,
    Prod.mk.injEq]
  by_cases hp : p₁ = p₂
  · subst hp
    rw [Finset.sum_eq_single p₁]
    · simp only [and_self, ↓reduceIte, one_mul]
      by_cases hq : q₁ = q₂
      · subst hq
        rw [Finset.sum_eq_single q₁]
        · simp
        · intro v _ hv
          have hqv : ¬ q₁ = v := fun h ↦ hv h.symm
          simp [hqv]
        · intro hmem
          exact (hmem (Finset.mem_univ q₁)).elim
      · simp only [hq]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hnot : ¬ (q₁ = v ∧ q₂ = v) := fun ⟨h1, h2⟩ ↦ hq (h1.trans h2.symm)
        simp [hnot]
    · intro u _ hu
      have hpu : ¬ p₁ = u := fun h ↦ hu h.symm
      simp [hpu]
    · intro hmem
      exact (hmem (Finset.mem_univ p₁)).elim
  · simp only [hp, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hnot : ¬ (p₁ = u ∧ p₂ = u) := fun ⟨h1, h2⟩ ↦ hp (h1.trans h2.symm)
    simp [hnot]

/-- **Union submultiplicativity of the strict vector chromatic number**: for any two finite simple
graphs `G₁, G₂` on a common vertex set `V`,
`strictVectorChromaticNumber (G₁ ⊔ G₂) ≤
  strictVectorChromaticNumber G₁ * strictVectorChromaticNumber G₂`. -/
theorem strictVectorChromaticNumber_sup_le_mul {V : Type*} [Fintype V]
    (G₁ G₂ : SimpleGraph V) :
    strictVectorChromaticNumber (G₁ ⊔ G₂) ≤
      strictVectorChromaticNumber G₁ * strictVectorChromaticNumber G₂ := by
  classical
  by_cases hV : IsEmpty V
  · simp
  · have : Nonempty V := not_isEmpty_iff.mp hV
    rw [strictVectorChromaticNumber_eq_lovaszTheta_compl,
      strictVectorChromaticNumber_eq_lovaszTheta_compl,
      strictVectorChromaticNumber_eq_lovaszTheta_compl,
      ← SimpleGraph.lovaszTheta_strongProd G₁ᶜ G₂ᶜ, SimpleGraph.lovaszTheta_le_iff]
    intro B hB
    rw [SimpleGraph.mem_lovaszThetaSet_iff] at hB
    rcases hB with ⟨hB_psd, hB_tr, hB_adj⟩
    let P : Matrix V (V × V) ℝ := Matrix.of fun u p ↦ if p = (u, u) then 1 else 0
    let B' : Matrix (V × V) (V × V) ℝ := Pᴴ * B * P
    have hB'_apply (p q : V × V) :
        B' p q = if p.1 = p.2 ∧ q.1 = q.2 then B p.1 q.1 else 0 :=
      diagLift_apply B p q
    have hB'_mem : B' ∈ (G₁ᶜ ⊠ G₂ᶜ).lovaszThetaSet := by
      rw [SimpleGraph.mem_lovaszThetaSet_iff]
      refine ⟨hB_psd.conjTranspose_mul_mul_same P, ?_, ?_⟩
      · simp only [Matrix.trace, Matrix.diag_apply, hB'_apply, and_self, Fintype.sum_prod_type]
        have hdiag_sum : (∑ u : V, ∑ v : V, if u = v then B u u else 0) = ∑ u : V, B u u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_eq_single u]
          · simp
          · intro v _ hvu
            have huv : ¬ u = v := fun h ↦ hvu h.symm
            simp [huv]
          · intro hmem
            exact (hmem (Finset.mem_univ u)).elim
        rw [hdiag_sum]
        exact hB_tr
      · rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ hadj
        rw [hB'_apply]
        dsimp only
        split_ifs with hdiag
        · rcases hdiag with ⟨rfl, rfl⟩
          rw [SimpleGraph.strongProd_adj] at hadj
          rcases hadj with ⟨hne, h1, h2⟩
          have hpq : p₁ ≠ q₁ := fun h ↦ hne (Prod.ext h h)
          have hc1 : G₁ᶜ.Adj p₁ q₁ := h1.resolve_left hpq
          have hc2 : G₂ᶜ.Adj p₁ q₁ := h2.resolve_left hpq
          rw [SimpleGraph.compl_adj] at hc1 hc2
          have hsup_compl : (G₁ ⊔ G₂)ᶜ.Adj p₁ q₁ := by
            rw [SimpleGraph.compl_adj, SimpleGraph.sup_adj]
            exact ⟨hpq, not_or.mpr ⟨hc1.2, hc2.2⟩⟩
          exact hB_adj p₁ q₁ hsup_compl
        · rfl
    have hB'_sum : (∑ p : V × V, ∑ q : V × V, B' p q) = ∑ u : V, ∑ v : V, B u v := by
      simp only [hB'_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_eq_single p₁]
      · refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [Finset.sum_eq_single q₁]
        · simp
        · intro q₂ _ hq
          have hne : ¬ q₁ = q₂ := fun h ↦ hq h.symm
          simp [hne]
        · intro hmem
          exact (hmem (Finset.mem_univ q₁)).elim
      · intro p₂ _ hp
        have hne : ¬ p₁ = p₂ := fun h ↦ hp h.symm
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ p₁)).elim
    rw [← hB'_sum]
    exact SimpleGraph.sum_le_lovaszTheta hB'_mem

/-- Iterated union submultiplicativity of `strictVectorChromaticNumber` over a nonempty finite
index family `Fin K` (`1 ≤ K`). -/
theorem strictVectorChromaticNumber_iSup_fin_le_prod {V : Type*} [Fintype V] {K : ℕ}
    (hK : 1 ≤ K) (H : Fin K → SimpleGraph V) :
    strictVectorChromaticNumber (⨆ i : Fin K, H i) ≤
      ∏ i : Fin K, strictVectorChromaticNumber (H i) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  clear hK
  induction m with
  | zero =>
    have hiSup : (⨆ i : Fin 1, H i) = H 0 :=
      le_antisymm (iSup_le fun i ↦ by rw [Subsingleton.elim i 0]) (le_iSup H 0)
    rw [hiSup, Fin.prod_univ_one]
  | succ m ih =>
    have hiSup : (⨆ i : Fin (m + 2), H i) = H 0 ⊔ ⨆ j : Fin (m + 1), H j.succ :=
      le_antisymm
        (iSup_le (Fin.cases le_sup_left fun j ↦
          (le_iSup (fun k : Fin (m + 1) ↦ H k.succ) j).trans le_sup_right))
        (sup_le (le_iSup H 0) (iSup_le fun j ↦ le_iSup H j.succ))
    rw [hiSup, Fin.prod_univ_succ]
    calc strictVectorChromaticNumber (H 0 ⊔ ⨆ j : Fin (m + 1), H j.succ)
        ≤ strictVectorChromaticNumber (H 0) *
            strictVectorChromaticNumber (⨆ j : Fin (m + 1), H j.succ) :=
          strictVectorChromaticNumber_sup_le_mul _ _
      _ ≤ strictVectorChromaticNumber (H 0) *
            ∏ j : Fin (m + 1), strictVectorChromaticNumber (H j.succ) :=
          mul_le_mul_of_nonneg_left (ih (fun j ↦ H j.succ))
            (strictVectorChromaticNumber_nonneg (H 0))

end UnionSubmultiplicativity

/-! ### 2. Marcus–Spielman–Srivastava Partitioning and Unit-Diagonal PSD Block Bounds -/

section SpectralPartitioning

/-- **Marcus–Spielman–Srivastava real finite-coordinate multiway isotropic partition**:
for `1 ≤ r`, `0 ≤ δ`, and vectors `u : Fin m → Fin d → ℝ` satisfying
`∑ i, u_i u_iᵀ = 1` and `u_i ⬝ᵥ u_i ≤ δ` for every `i`, there exists a pairwise-disjoint
`r`-partition `T : Fin r → Finset (Fin m)` covering `Fin m` such that
`‖∑_{i ∈ T j} u_i u_iᵀ‖ ≤ (1 / √r + √δ) ^ 2` for every `j : Fin r`. -/
theorem marcus_spielman_srivastava_partition {r d m : ℕ} (hr : 1 ≤ r)
    {δ : ℝ} (hδ : 0 ≤ δ) (u : Fin m → Fin d → ℝ)
    (hiso : Matrix.sumVecMulVec u = (1 : Matrix (Fin d) (Fin d) ℝ))
    (hnorm : ∀ i : Fin m, u i ⬝ᵥ u i ≤ δ) :
    ∃ T : Fin r → Finset (Fin m),
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
      (∀ i : Fin m, ∃ j : Fin r, i ∈ T j) ∧
      ∀ j : Fin r,
        ‖Matrix.finsetSumVecMulVec (T j) u‖ ≤ (1 / Real.sqrt r + Real.sqrt δ) ^ 2 := by
  obtain ⟨T, hdisj, hcov, -, hop⟩ :=
    Matrix.marcusSpielmanSrivastava_isotropic_partition_real hr u hδ hiso hnorm
  exact ⟨T, hdisj, hcov, hop⟩

/-- **Unit-diagonal positive-semidefinite principal-block partition lemma**:
every real positive-semidefinite matrix `M : Matrix S S ℝ` on a finite index set `S` with unit
diagonal `∀ s, M s s = 1` admits, for every `1 ≤ q`, a pairwise-disjoint `q`-partition
`T : Fin q → Finset S` covering `S` such that every zero-masked principal block satisfies
`‖M.zeroMaskedBlock (T i)‖ ≤ (√(‖M‖ / q) + 1) ^ 2`. -/
theorem exists_principal_partition_opNorm_le {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) (hdiag : ∀ s : S, M s s = 1)
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ T : Fin q → Finset S,
      (∀ i j : Fin q, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ s : S, ∃ i : Fin q, s ∈ T i) ∧
      ∀ i : Fin q, ‖M.zeroMaskedBlock (T i)‖ ≤ (Real.sqrt (‖M‖ / q) + 1) ^ 2 :=
  hM.exists_zeroMaskedBlock_partition_opNorm_le hdiag hq

end SpectralPartitioning

/-! ### 3. Partition Edge-Deletion Subgraph and Semidefinite Certificate -/

section PartitionCertificate

/-- Spanning subgraph of `G` obtained by deleting every edge whose two endpoints lie in a common
cell `T i` of a family `T : Fin q → Finset V`. -/
def partitionDeletedGraph {V : Type*} (G : SimpleGraph V) {q : ℕ} (T : Fin q → Finset V) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∀ i : Fin q, ¬ (u ∈ T i ∧ v ∈ T i)
  symm := ⟨fun _ _ ⟨hadj, hno⟩ ↦ ⟨hadj.symm, fun i ⟨hv, hu⟩ ↦ hno i ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G.ne_of_adj hadj rfl⟩

/-- Definitional unfolding of `partitionDeletedGraph`. -/
theorem partitionDeletedGraph_def {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (T : Fin q → Finset V) (u v : V) :
    (partitionDeletedGraph G T).Adj u v = (G.Adj u v ∧ ∀ i : Fin q, ¬ (u ∈ T i ∧ v ∈ T i)) := by
  rfl

/-- Adjacency characterization for `partitionDeletedGraph`. -/
@[simp, grind =]
theorem partitionDeletedGraph_adj {V : Type*} {G : SimpleGraph V} {q : ℕ}
    {T : Fin q → Finset V} {u v : V} :
    (partitionDeletedGraph G T).Adj u v ↔ G.Adj u v ∧ ∀ i : Fin q, ¬ (u ∈ T i ∧ v ∈ T i) := by
  rfl

/-- `partitionDeletedGraph G T` is a spanning subgraph of `G`. -/
theorem partitionDeletedGraph_le {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (T : Fin q → Finset V) :
    partitionDeletedGraph G T ≤ G :=
  fun _ _ h ↦ h.1

/-- Whenever `T : Fin q → Finset V` covers `V`, `partitionDeletedGraph G T` is `q`-colorable. -/
theorem colorable_partitionDeletedGraph {V : Type*} (G : SimpleGraph V) {q : ℕ}
    {T : Fin q → Finset V} (hcov : ∀ v : V, ∃ i : Fin q, v ∈ T i) :
    (partitionDeletedGraph G T).Colorable q := by
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ (hcov v).choose) ?_⟩
  intro u v hadj heq
  exact hadj.2 (hcov u).choose ⟨(hcov u).choose_spec, heq ▸ (hcov v).choose_spec⟩

/-- Whenever `T : Fin q → Finset V` covers `V`, the chromatic number of `partitionDeletedGraph G T`
is at most `q`. -/
theorem chromaticNumber_toNat_partitionDeletedGraph_le {V : Type*} (G : SimpleGraph V) {q : ℕ}
    {T : Fin q → Finset V} (hcov : ∀ v : V, ∃ i : Fin q, v ∈ T i) :
    (partitionDeletedGraph G T).chromaticNumber.toNat ≤ q :=
  ENat.toNat_le_of_le_natCast (colorable_partitionDeletedGraph G hcov).chromaticNumber_le

/-- The semidefinite matrix certificate
`1 + (1 / 4) • (M - ∑ i : Fin q, M.zeroMaskedBlock (T i))` associated to a matrix `M` and a
vertex-subset family `T : Fin q → Finset V`. -/
noncomputable def partitionCertificateMatrix {V : Type*} [DecidableEq V]
    (M : Matrix V V ℝ) {q : ℕ} (T : Fin q → Finset V) : Matrix V V ℝ :=
  1 + (1 / 4 : ℝ) • (M - ∑ i : Fin q, M.zeroMaskedBlock (T i))

/-- Definitional unfolding of `partitionCertificateMatrix`. -/
theorem partitionCertificateMatrix_def {V : Type*} [DecidableEq V]
    (M : Matrix V V ℝ) {q : ℕ} (T : Fin q → Finset V) :
    partitionCertificateMatrix M T =
      1 + (1 / 4 : ℝ) • (M - ∑ i : Fin q, M.zeroMaskedBlock (T i)) := by
  rfl

/-- Entrywise formula for `partitionCertificateMatrix`. -/
@[simp, grind =]
theorem partitionCertificateMatrix_apply {V : Type*} [DecidableEq V]
    (M : Matrix V V ℝ) {q : ℕ} (T : Fin q → Finset V) (u v : V) :
    partitionCertificateMatrix M T u v =
      (1 : Matrix V V ℝ) u v +
        (1 / 4 : ℝ) * (M u v - ∑ i : Fin q, M.zeroMaskedBlock (T i) u v) := by
  simp [partitionCertificateMatrix, Matrix.sum_apply]

private lemma zeroMaskedBlock_idem {V : Type*} [DecidableEq V] (M : Matrix V V ℝ)
    (S : Finset V) :
    (M.zeroMaskedBlock S).zeroMaskedBlock S = M.zeroMaskedBlock S := by
  ext u v
  simp only [Matrix.zeroMaskedBlock_apply]
  split_ifs <;> rfl

private lemma dotProduct_zeroMaskedBlock_le_four_mul {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosSemidef) {S : Finset V}
    (hnorm : ‖M.zeroMaskedBlock S‖ ≤ 4) (x : V → ℝ) :
    x ⬝ᵥ (M.zeroMaskedBlock S *ᵥ x) ≤
      4 * ((fun s ↦ if s ∈ S then x s else 0) ⬝ᵥ (fun s ↦ if s ∈ S then x s else 0)) := by
  let B : Matrix V V ℝ := M.zeroMaskedBlock S
  let xS : V → ℝ := fun s ↦ if s ∈ S then x s else 0
  have hB_psd : B.PosSemidef := hM.zeroMaskedBlock S
  have hB_le : B ≤ (4 : ℝ) • (1 : Matrix V V ℝ) :=
    hB_psd.le_smul_one_of_l2_opNorm_le hnorm
  have hquad_nonneg : 0 ≤ xS ⬝ᵥ (((4 : ℝ) • (1 : Matrix V V ℝ) - B) *ᵥ xS) := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hB_le).dotProduct_mulVec_nonneg xS
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad_nonneg
  have hidem : x ⬝ᵥ (B *ᵥ x) = xS ⬝ᵥ (B *ᵥ xS) := by
    have h := Matrix.dotProduct_zeroMaskedBlock_mulVec B S x x
    rwa [zeroMaskedBlock_idem M S] at h
  exact hidem.trans_le hquad_nonneg

private lemma isHermitian_partitionCertificateMatrix {V : Type*} [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {q : ℕ} (T : Fin q → Finset V) :
    (partitionCertificateMatrix M T).IsHermitian := by
  have hM_symm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM
  refine Matrix.IsSymm.isHermitian ?_
  rw [Matrix.IsSymm]
  ext u v
  simp only [Matrix.transpose_apply, partitionCertificateMatrix_apply]
  have h1 : (1 : Matrix V V ℝ) v u = (1 : Matrix V V ℝ) u v := by
    by_cases huv : u = v
    · subst huv; rfl
    · rw [Matrix.one_apply_ne huv, Matrix.one_apply_ne (Ne.symm huv)]
  have hsum : (∑ i : Fin q, M.zeroMaskedBlock (T i) v u) =
      ∑ i : Fin q, M.zeroMaskedBlock (T i) u v := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hM_symm.zeroMaskedBlock (T i)).apply u v
  rw [h1, hM_symm.apply u v, hsum]

/-- **Quadratic-form lower bound for `partitionCertificateMatrix`**: if `M` is positive
semidefinite and `T : Fin q → Finset V` is a pairwise-disjoint covering of `V` with
`‖M.zeroMaskedBlock (T i)‖ ≤ 4` for every `i`, then
`(1 / 4) * (x ⬝ᵥ (M *ᵥ x)) ≤ x ⬝ᵥ (partitionCertificateMatrix M T *ᵥ x)` for every `x : V → ℝ`. -/
theorem quarter_dotProduct_le_partitionCertificateMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosSemidef) {q : ℕ} {T : Fin q → Finset V}
    (hdisj : ∀ i j : Fin q, i ≠ j → Disjoint (T i) (T j))
    (hcov : ∀ s : V, ∃ i : Fin q, s ∈ T i)
    (hblock : ∀ i : Fin q, ‖M.zeroMaskedBlock (T i)‖ ≤ 4) (x : V → ℝ) :
    (1 / 4 : ℝ) * (x ⬝ᵥ (M *ᵥ x)) ≤ x ⬝ᵥ (partitionCertificateMatrix M T *ᵥ x) := by
  have hsum_le :
      (∑ i : Fin q, x ⬝ᵥ (M.zeroMaskedBlock (T i) *ᵥ x)) ≤ 4 * (x ⬝ᵥ x) := by
    calc ∑ i : Fin q, x ⬝ᵥ (M.zeroMaskedBlock (T i) *ᵥ x)
        ≤ ∑ i : Fin q,
            4 * ((fun s ↦ if s ∈ T i then x s else 0) ⬝ᵥ
              (fun s ↦ if s ∈ T i then x s else 0)) :=
          Finset.sum_le_sum fun i _ ↦
            dotProduct_zeroMaskedBlock_le_four_mul hM (hblock i) x
      _ = 4 * ∑ i : Fin q,
            ((fun s ↦ if s ∈ T i then x s else 0) ⬝ᵥ
              (fun s ↦ if s ∈ T i then x s else 0)) :=
          (Finset.mul_sum _ _ _).symm
      _ = 4 * (x ⬝ᵥ x) := by
          rw [Matrix.sum_dotProduct_restrict_of_partition hdisj hcov x]
  have hexp :
      x ⬝ᵥ (partitionCertificateMatrix M T *ᵥ x) =
        x ⬝ᵥ x + (1 / 4 : ℝ) *
          (x ⬝ᵥ (M *ᵥ x) - ∑ i : Fin q, x ⬝ᵥ (M.zeroMaskedBlock (T i) *ᵥ x)) := by
    rw [partitionCertificateMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, dotProduct_sub]
    congr 2
    have hsum_mulVec :
        (∑ i : Fin q, M.zeroMaskedBlock (T i)) *ᵥ x =
          ∑ i : Fin q, M.zeroMaskedBlock (T i) *ᵥ x := by
      ext u
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum_mulVec, dotProduct_sum]
  rw [hexp]
  linarith

/-- **Feasibility of `partitionCertificateMatrix`**: if `M ∈ strictVectorMatrixSet G` and
`T : Fin q → Finset V` is a pairwise-disjoint covering of `V` with
`‖M.zeroMaskedBlock (T i)‖ ≤ 4` for every `i`, then
`partitionCertificateMatrix M T ∈ strictVectorMatrixSet (partitionDeletedGraph G T)`. -/
theorem partitionCertificateMatrix_mem_strictVectorMatrixSet
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ strictVectorMatrixSet G) {q : ℕ} {T : Fin q → Finset V}
    (hdisj : ∀ i j : Fin q, i ≠ j → Disjoint (T i) (T j))
    (hcov : ∀ s : V, ∃ i : Fin q, s ∈ T i)
    (hblock : ∀ i : Fin q, ‖M.zeroMaskedBlock (T i)‖ ≤ 4) :
    partitionCertificateMatrix M T ∈ strictVectorMatrixSet (partitionDeletedGraph G T) := by
  rw [mem_strictVectorMatrixSet_iff] at hM ⊢
  rcases hM with ⟨hM_psd, hM_diag, hM_off⟩
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_partitionCertificateMatrix hM_psd.isHermitian T) fun x ↦ ?_
    simp only [star_trivial]
    have hMx : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
      simpa only [star_trivial] using hM_psd.dotProduct_mulVec_nonneg x
    have hlow := quarter_dotProduct_le_partitionCertificateMatrix hM_psd hdisj hcov hblock x
    linarith
  · intro u
    rw [partitionCertificateMatrix_apply, Matrix.one_apply_eq,
      Matrix.sum_zeroMaskedBlock_diag_of_partition M hdisj hcov u, sub_self, mul_zero, add_zero]
  · intro u v huv hna
    rw [partitionDeletedGraph_adj] at hna
    rw [partitionCertificateMatrix_apply, Matrix.one_apply_ne huv, zero_add]
    by_cases hadj : G.Adj u v
    · have hex : ∃ i : Fin q, u ∈ T i ∧ v ∈ T i := by
        by_contra hall
        push Not at hall
        exact hna ⟨hadj, fun i ⟨hu, hv⟩ ↦ hall i hu hv⟩
      obtain ⟨i₀, hui₀, hvi₀⟩ := hex
      have hsum_eq : (∑ j : Fin q, M.zeroMaskedBlock (T j) u v) = M u v := by
        rw [Finset.sum_eq_single i₀]
        · simp [hui₀, hvi₀]
        · intro j _ hji₀
          have hnot : u ∉ T j :=
            Finset.disjoint_left.mp (hdisj i₀ j hji₀.symm) hui₀
          simp [hnot]
        · intro hmem
          exact (hmem (Finset.mem_univ i₀)).elim
      rw [hsum_eq, sub_self, mul_zero]
    · have hMuv : M u v = 0 := hM_off u v huv hadj
      have hsum_zero : (∑ j : Fin q, M.zeroMaskedBlock (T j) u v) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Matrix.zeroMaskedBlock_apply, hMuv]
      rw [hMuv, hsum_zero, sub_self, mul_zero]

end PartitionCertificate

/-! ### 4. Subgraph Chromatic-Control Lemma and $\chi$-Amenability of $\overline{\vartheta}$ -/

section SubgraphChromaticControl

private lemma dotProduct_mulVec_le_opNorm_of_unit {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) {u : V → ℝ} (hu : u ⬝ᵥ u = 1) :
    u ⬝ᵥ (A *ᵥ u) ≤ ‖A‖ := by
  have hle : A ≤ ‖A‖ • (1 : Matrix V V ℝ) := hA.le_l2_opNorm_smul_one
  have hquad : 0 ≤ u ⬝ᵥ ((‖A‖ • (1 : Matrix V V ℝ) - A) *ᵥ u) := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg u
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, hu, mul_one, sub_nonneg] at hquad
  exact hquad

private lemma exists_unit_eigenvector_eq_opNorm {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ (M *ᵥ u) = ‖M‖ := by
  let lam : ℝ := hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hnorm_eq : ‖M‖ = lam := hM.l2_opNorm_eq_eigenvalues₀_zero
  let eqv : Fin (Fintype.card V) ≃ V :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let u : V → ℝ :=
    (hM.isHermitian.eigenvectorBasis (eqv ⟨0, Fintype.card_pos⟩)).ofLp
  have hu_norm : u ⬝ᵥ u = 1 := by
    have hsq := congrArg (· ^ 2)
      (hM.isHermitian.eigenvectorBasis.norm_eq_one (eqv ⟨0, Fintype.card_pos⟩))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [dotProduct, sq] using hsq
  have hu_eig : M *ᵥ u = lam • u := by
    have h := hM.isHermitian.mulVec_eigenvectorBasis (eqv ⟨0, Fintype.card_pos⟩)
    rwa [hM.isHermitian.eigenvalues_apply_equivOfCardEq] at h
  refine ⟨u, hu_norm, ?_⟩
  rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, hnorm_eq]

/-- **Sharp spanning-subgraph chromatic control for $\overline{\vartheta}$**: every finite simple
graph `G` admits a spanning subgraph `G' ≤ G` satisfying
`strictVectorChromaticNumber G / 4 ≤ strictVectorChromaticNumber G'` and
`(G'.chromaticNumber.toNat : ℝ) ≤ 8 * strictVectorChromaticNumber G'`. -/
theorem exists_spanning_strictVectorChromaticNumber_quarter_chi_bound
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ G' ≤ G,
      strictVectorChromaticNumber G / 4 ≤ strictVectorChromaticNumber G' ∧
        (G'.chromaticNumber.toNat : ℝ) ≤ 8 * strictVectorChromaticNumber G' := by
  by_cases hV : IsEmpty V
  · refine ⟨G, le_rfl, ?_, ?_⟩
    · simp
    · simp
  · classical
    have : Nonempty V := not_isEmpty_iff.mp hV
    set z : ℝ := strictVectorChromaticNumber G
    have hz1 : 1 ≤ z := one_le_strictVectorChromaticNumber G
    have hz_pos : 0 < z := zero_lt_one.trans_le hz1
    obtain ⟨M, hM_mem, hM_norm⟩ := exists_mem_strictVectorMatrixSet_eq G
    have hM_psd : M.PosSemidef := (mem_strictVectorMatrixSet_iff.mp hM_mem).1
    have hM_diag : ∀ s : V, M s s = 1 := (mem_strictVectorMatrixSet_iff.mp hM_mem).2.1
    set q : ℕ := Nat.ceil z
    have hq1 : 1 ≤ q := Nat.ceil_pos.mpr hz_pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hz_le_q : z ≤ (q : ℝ) := Nat.le_ceil z
    have hq_le_two_z : (q : ℝ) ≤ 2 * z := by
      have hlt : (q : ℝ) < z + 1 := Nat.ceil_lt_add_one hz_pos.le
      linarith
    obtain ⟨T, hdisj, hcov, hblock_raw⟩ :=
      exists_principal_partition_opNorm_le hM_psd hM_diag hq1
    have hblock_four : ∀ i : Fin q, ‖M.zeroMaskedBlock (T i)‖ ≤ 4 := by
      intro i
      have hdiv_le : ‖M‖ / (q : ℝ) ≤ 1 := by
        rw [hM_norm]
        exact (div_le_one hq_pos).mpr hz_le_q
      have hsqrt_le : Real.sqrt (‖M‖ / (q : ℝ)) ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdiv_le
      have hsqrt_nn : 0 ≤ Real.sqrt (‖M‖ / (q : ℝ)) := Real.sqrt_nonneg _
      have hsq_le : (Real.sqrt (‖M‖ / (q : ℝ)) + 1) ^ 2 ≤ 4 := by nlinarith
      exact (hblock_raw i).trans hsq_le
    let G₁ : SimpleGraph V := partitionDeletedGraph G T
    let M' : Matrix V V ℝ := partitionCertificateMatrix M T
    have hM'_mem : M' ∈ strictVectorMatrixSet G₁ :=
      partitionCertificateMatrix_mem_strictVectorMatrixSet hM_mem hdisj hcov hblock_four
    have hM'_psd : M'.PosSemidef := (mem_strictVectorMatrixSet_iff.mp hM'_mem).1
    obtain ⟨u, hu_norm, hu_ray⟩ := exists_unit_eigenvector_eq_opNorm hM_psd
    have hquarter : z / 4 ≤ strictVectorChromaticNumber G₁ := by
      have hlow := quarter_dotProduct_le_partitionCertificateMatrix hM_psd hdisj hcov hblock_four u
      have hup : u ⬝ᵥ (M' *ᵥ u) ≤ ‖M'‖ := dotProduct_mulVec_le_opNorm_of_unit hM'_psd hu_norm
      have hfeas : ‖M'‖ ≤ strictVectorChromaticNumber G₁ :=
        norm_le_strictVectorChromaticNumber hM'_mem
      rw [hu_ray, hM_norm] at hlow
      linarith
    have hchi_nat : G₁.chromaticNumber.toNat ≤ q :=
      chromaticNumber_toNat_partitionDeletedGraph_le G hcov
    have hchi_real : (G₁.chromaticNumber.toNat : ℝ) ≤ 8 * strictVectorChromaticNumber G₁ := by
      have hchi_q : (G₁.chromaticNumber.toNat : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hchi_nat
      linarith
    exact ⟨G₁, partitionDeletedGraph_le G T, hquarter, hchi_real⟩

/-- **Spanning-subgraph chromatic-control lemma for $\overline{\vartheta}$**: every finite simple
graph `G` admits a spanning subgraph `G' ≤ G` satisfying
`strictVectorChromaticNumber G / 8 ≤ strictVectorChromaticNumber G'` and
`(G'.chromaticNumber.toNat : ℝ) ≤ 8 * strictVectorChromaticNumber G'`. -/
theorem exists_spanning_strictVectorChromaticNumber_chi_bound
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ G' ≤ G,
      strictVectorChromaticNumber G / 8 ≤ strictVectorChromaticNumber G' ∧
        (G'.chromaticNumber.toNat : ℝ) ≤ 8 * strictVectorChromaticNumber G' := by
  obtain ⟨G', hle, hquarter, hchi⟩ :=
    exists_spanning_strictVectorChromaticNumber_quarter_chi_bound G
  have hnn : 0 ≤ strictVectorChromaticNumber G := strictVectorChromaticNumber_nonneg G
  exact ⟨G', hle, by linarith, hchi⟩

/-- **Subgraph chromatic-control lemma for $\overline{\vartheta}$**: every finite simple graph `G`
contains a subgraph `G' : G.Subgraph` satisfying
`strictVectorChromaticNumber G / 8 ≤ strictVectorChromaticNumber G'.coe` and
`(G'.coe.chromaticNumber.toNat : ℝ) ≤ 8 * strictVectorChromaticNumber G'.coe`. -/
theorem exists_subgraph_strictVectorChromaticNumber_chi_bound
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ G' : G.Subgraph,
      ∀ [Fintype G'.verts],
        strictVectorChromaticNumber G / 8 ≤ strictVectorChromaticNumber G'.coe ∧
          (G'.coe.chromaticNumber.toNat : ℝ) ≤ 8 * strictVectorChromaticNumber G'.coe := by
  obtain ⟨G₁, hG₁_le, htheta, hchi⟩ :=
    exists_spanning_strictVectorChromaticNumber_chi_bound G
  let G' : G.Subgraph :=
    { verts := Set.univ
      Adj := G₁.Adj
      adj_sub := fun h ↦ hG₁_le h
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := G₁.symm }
  let iso : G'.coe ≃g G₁ :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Set.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hchi_eq : G'.coe.chromaticNumber = G₁.chromaticNumber :=
    le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom iso.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom iso.symm.toHom)
  refine ⟨G', fun [Fintype G'.verts] ↦ ?_⟩
  rw [strictVectorChromaticNumber_congr iso, hchi_eq]
  exact ⟨htheta, hchi⟩

/-- **$\chi$-amenability of the strict vector chromatic number $\overline{\vartheta}$**:
`strictVectorChromaticNumber` is nonnegative, submultiplicative under graph unions, and satisfies
the subgraph chromatic-control condition with constant `C = 8`. -/
theorem isChiAmenable_strictVectorChromaticNumber :
    IsChiAmenable.{u} (@strictVectorChromaticNumber) := by
  rw [isChiAmenable_def]
  exact ⟨fun G ↦ strictVectorChromaticNumber_nonneg G,
    fun G₁ G₂ ↦ strictVectorChromaticNumber_sup_le_mul G₁ G₂,
    8, by norm_num, fun G ↦ exists_subgraph_strictVectorChromaticNumber_chi_bound G⟩

end SubgraphChromaticControl

end Papers.arxiv_2608_02522
