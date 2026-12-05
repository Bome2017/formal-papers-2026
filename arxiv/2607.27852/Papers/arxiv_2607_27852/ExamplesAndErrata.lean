module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, "On the Strong Structural
   Controllability of Matrix-Weighted Networks", arXiv:2607.27852 (v1),
   https://arxiv.org/abs/2607.27852. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27852.DiscoveryAndObservability
public import Papers.arxiv_2607_27852.NetworkDynamics
public import Papers.arxiv_2607_27852.SqueezeAndBasis

/-!
# Numerical Examples and Errata Counterexamples

Formalizes all five numerical examples in Section 4 (`0729djhf.tex:314-481`) and compiling
counterexamples on genuine network and digraph carriers for the three source discrepancies in
`arXiv:2607.27852v1` (*On the Strong Structural Controllability of Matrix-Weighted Networks* by
Lanhao Zhao), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2607_27852

section MatrixHelpers

/-- Explicit `2 × 2` matrix `[[a, b], [c, d]]` over `R`. -/
@[expose] def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp] theorem mat2_zero_zero {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl
@[simp] theorem mat2_zero_one {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl
@[simp] theorem mat2_one_zero {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl
@[simp] theorem mat2_one_one {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl

private theorem sum_fin3_filter {M : Type*} [AddCommMonoid M] (P : Fin 3 → Prop)
    [DecidablePred P] (f : Fin 3 → M) :
    ∑ t ∈ Finset.univ.filter P, f t =
      (if P 0 then f 0 else 0) + (if P 1 then f 1 else 0) + (if P 2 then f 2 else 0) := by
  rw [Finset.sum_filter, Fin.sum_univ_three]

private theorem sum_fin4_filter {M : Type*} [AddCommMonoid M] (P : Fin 4 → Prop)
    [DecidablePred P] (f : Fin 4 → M) :
    ∑ t ∈ Finset.univ.filter P, f t =
      (if P 0 then f 0 else 0) + (if P 1 then f 1 else 0) +
        (if P 2 then f 2 else 0) + (if P 3 then f 3 else 0) := by
  rw [Finset.sum_filter, Fin.sum_univ_four]

private theorem sum_fin8_filter {M : Type*} [AddCommMonoid M] (P : Fin 8 → Prop)
    [DecidablePred P] (f : Fin 8 → M) :
    ∑ t ∈ Finset.univ.filter P, f t =
      (if P 0 then f 0 else 0) + (if P 1 then f 1 else 0) +
        (if P 2 then f 2 else 0) + (if P 3 then f 3 else 0) +
        (if P 4 then f 4 else 0) + (if P 5 then f 5 else 0) +
        (if P 6 then f 6 else 0) + (if P 7 then f 7 else 0) := by
  rw [Finset.sum_filter, Fin.sum_univ_eight]

private theorem ldpMaxDist_eq_of_forall {V : Type*} [Fintype V] {D : Digraph V}
    {leaders : Finset V} {k : ℕ} {v₀ : V} (hv₀ : ldpDist D leaders v₀ = (k : ℕ))
    (hle : ∀ v : V, ldpDist D leaders v < ⊤ → (ldpDist D leaders v).toNat ≤ k) :
    ldpMaxDist D leaders = k := by
  refine le_antisymm (Finset.sup_le fun v hv ↦ hle v (Finset.mem_filter.mp hv).2) ?_
  have hmem : v₀ ∈ Finset.univ.filter (fun v ↦ ldpDist D leaders v < ⊤) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀ ▸ ENat.natCast_lt_top k⟩
  exact (by simp [hv₀] : k ≤ (ldpDist D leaders v₀).toNat).trans
    (Finset.le_sup (f := fun v ↦ (ldpDist D leaders v).toNat) hmem)

private theorem rank_le_two_of_span_pair {α β : Type*} [Finite α] [Fintype β]
    (M : Matrix α β ℝ) (u₁ u₂ : α → ℝ)
    (hrange : LinearMap.range M.mulVecLin ≤ Submodule.span ℝ ({u₁, u₂} : Set (α → ℝ))) :
    M.rank ≤ 2 := by
  classical
  calc
    M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ ({u₁, u₂} : Set (α → ℝ))) :=
      Submodule.finrank_mono hrange
    _ ≤ ({u₁, u₂} : Set (α → ℝ)).toFinset.card := finrank_span_le_card _
    _ ≤ 2 := by simpa using Finset.card_insert_le u₁ ({u₂} : Finset (α → ℝ))

private theorem finrank_ge_of_li {M : Type*} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
    {n : ℕ} (v : Fin n → M) (W : Submodule ℝ M) (hv_mem : Set.range v ⊆ W)
    (hv_li : LinearIndependent ℝ v) : n ≤ Module.finrank ℝ W := by
  simpa [finrank_span_eq_card hv_li] using Submodule.finrank_mono (Submodule.span_le.mpr hv_mem)

end MatrixHelpers

section Example1

/-- Internal `2 × 2` agent dynamics matrix `A = [[0, 1], [-2, -3]]` (`0729djhf.tex:374`). -/
def ex1Dyn : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 (-2) (-3)

/-- Leader-to-Ring-1 weight block `(22)` in Example 1 (`0729djhf.tex:379`). -/
def ex1W21 : Matrix (Fin 2) (Fin 2) ℝ := mat2 2 (-1) 1 4
/-- Ring-1 cycle weight block `(23)` in Example 1 (`0729djhf.tex:380`). -/
def ex1W24 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 3 (-2) 5
/-- Inter-layer weight block `(24)` in Example 1 (`0729djhf.tex:381`). -/
def ex1W52 : Matrix (Fin 2) (Fin 2) ℝ := mat2 3 0 1 2
/-- Ring-2 cycle weight block `(25)` in Example 1 (`0729djhf.tex:382`). -/
def ex1W57 : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 (-2) 4 1
/-- Ring-2-to-sink weight block `(26)` in Example 1 (`0729djhf.tex:383`). -/
def ex1W85 : Matrix (Fin 2) (Fin 2) ℝ := mat2 (-1) 1 2 3

/-- Directed matrix adjacency weights of the 8-node network in Example 1
(`0729djhf.tex:363-384`). -/
def ex1Adj : Fin 8 → Fin 8 → Matrix (Fin 2) (Fin 2) ℝ
  | 1, 0 | 2, 0 | 3, 0 => ex1W21
  | 1, 3 | 2, 1 | 3, 2 => ex1W24
  | 4, 1 | 5, 2 | 6, 3 => ex1W52
  | 4, 6 | 5, 4 | 6, 5 => ex1W57
  | 7, 4 | 7, 5 | 7, 6 => ex1W85
  | _, _ => 0

/-- The 8-node directed matrix-weighted network of Example 1 (`0729djhf.tex:314-389`). -/
def ex1Net : MatrixWeightedNetwork (Fin 8) (Fin 2) where
  adj := ex1Adj
  adj_diag v := by fin_cases v <;> rfl
  dyn := ex1Dyn
  leaders := {0}

/-- Equitable partition `π_1 = {{v_1}, {v_2, v_3, v_4}, {v_5, v_6, v_7}, {v_8}}`
(`0729djhf.tex:386`). -/
def ex1Part : Fin 8 → Fin 4
  | 0 => 0
  | 1 | 2 | 3 => 1
  | 4 | 5 | 6 => 2
  | 7 => 3

private theorem ex1_cellSum (r : Fin 8) (c : Fin 4) :
    ∑ t ∈ Finset.univ.filter (fun t ↦ ex1Part t = c), ex1Net.adj r t =
      match ex1Part r, c with
      | 1, 0 => ex1W21 | 1, 1 => ex1W24 | 2, 1 => ex1W52
      | 2, 2 => ex1W57 | 3, 2 => ex1W85 + ex1W85 + ex1W85 | _, _ => 0 := by
  rw [sum_fin8_filter]; fin_cases r <;> fin_cases c <;> simp [ex1Net, ex1Part, ex1Adj, add_assoc]

/-- `ex1Part` is a matrix equitable partition for `ex1Net.adj` (`0729djhf.tex:386`). -/
theorem ex1Part_isMatrixEquitable : IsMatrixEquitable ex1Part ex1Net.adj :=
  fun r s hrs c ↦ by rw [ex1_cellSum r c, ex1_cellSum s c, hrs]

/-- The leader `{0}` forms a singleton cell in `ex1Part`. -/
theorem ex1Part_leader_singleton :
    ∀ l ∈ ex1Net.leaders, ∀ u : Fin 8, ex1Part u = ex1Part l → u = l := by
  intro l hl u hu; simp only [ex1Net, Finset.mem_singleton] at hl; subst hl
  fin_cases u <;> simp [ex1Part] at hu ⊢

/-- **Example 1 (`Theorem 1`)** (`0729djhf.tex:386`): `dim(W') ≤ 4 * 2 = 8 < 16`. -/
theorem ex1_finrank_sscsSubspace_le (adm : Set (MatrixWeightedNetwork (Fin 8) (Fin 2)))
    (hadm : ex1Net ∈ adm) :
    Module.finrank ℝ (sscsSubspace adm) ≤ 8 ∧ Module.finrank ℝ (sscsSubspace adm) < 16 :=
  ⟨finrank_sscsSubspace_le adm hadm ex1Part_isMatrixEquitable ex1Part_leader_singleton,
    finrank_sscsSubspace_lt adm hadm ex1Part_isMatrixEquitable ex1Part_leader_singleton (by decide)⟩

/-- **Example 1 (`Theorem 7`)** (`0729djhf.tex:386`): invariant uncontrollable subspace has
dimension at least `16 - 8 = 8`. -/
theorem ex1_le_finrank_invariantUncontrollableSubspace
    (adm : Set (MatrixWeightedNetwork (Fin 8) (Fin 2))) (hadm : ex1Net ∈ adm) :
    8 ≤ Module.finrank ℝ (invariantUncontrollableSubspace (sscsSubspace adm)) :=
  le_finrank_invariantUncontrollableSubspace_sscs adm hadm
    ex1Part_isMatrixEquitable ex1Part_leader_singleton

/-- Dual equitable partition `π_dual = {{v_8}, {v_5, v_6, v_7}, {v_2, v_3, v_4}, {v_1}}`
(`0729djhf.tex:388`). -/
def ex1DualPart : Fin 8 → Fin 4
  | 7 => 0
  | 4 | 5 | 6 => 1
  | 1 | 2 | 3 => 2
  | 0 => 3

private theorem ex1_dualCellSum (r : Fin 8) (c : Fin 4) :
    ∑ t ∈ Finset.univ.filter (fun t ↦ ex1DualPart t = c), dualAdj ex1Net r t =
      match ex1DualPart r, c with
      | 1, 0 => ex1W85ᵀ | 1, 1 => ex1W57ᵀ | 2, 1 => ex1W52ᵀ
      | 2, 2 => ex1W24ᵀ | 3, 2 => ex1W21ᵀ + ex1W21ᵀ + ex1W21ᵀ | _, _ => 0 := by
  rw [sum_fin8_filter]
  ext a b
  fin_cases r <;> fin_cases c <;> simp [ex1Net, ex1DualPart, ex1Adj, add_assoc]

/-- `ex1DualPart` is equitable for `dualAdj ex1Net` (`0729djhf.tex:388`). -/
theorem ex1DualPart_isMatrixEquitable : IsMatrixEquitable ex1DualPart (dualAdj ex1Net) :=
  fun r s hrs c ↦ by rw [ex1_dualCellSum r c, ex1_dualCellSum s c, hrs]

private theorem ex1_inDegree_eq (r : Fin 8) :
    ex1Net.inDegree r =
      match ex1DualPart r with
      | 0 => ex1W85 + ex1W85 + ex1W85 | 1 => ex1W52 + ex1W57
      | 2 => ex1W21 + ex1W24 | 3 => 0 := by
  rw [MatrixWeightedNetwork.inDegree_def, Fin.sum_univ_eight]
  fin_cases r <;> simp [ex1Net, ex1DualPart, ex1Adj, add_comm]

/-- `ex1Net.inDegree` is constant on each cell of `ex1DualPart`. -/
theorem ex1DualPart_inDegree_const :
    ∀ r s : Fin 8, ex1DualPart r = ex1DualPart s → ex1Net.inDegree r = ex1Net.inDegree s :=
  fun r s hrs ↦ by rw [ex1_inDegree_eq r, ex1_inDegree_eq s, hrs]

/-- Sensor `{7}` (`{v_8}`) forms a singleton cell of `ex1DualPart`. -/
theorem ex1DualPart_sensor_singleton :
    ∀ l ∈ ({7} : Finset (Fin 8)), ∀ u : Fin 8, ex1DualPart u = ex1DualPart l → u = l := by
  intro l hl u hu; simp only [Finset.mem_singleton] at hl; subst hl
  fin_cases u <;> simp [ex1DualPart] at hu ⊢

/-- **Example 1 (`Theorem 8`)** (`0729djhf.tex:388`): observability rank with sensor at `v_8` is at
most `4 * 2 = 8`. -/
theorem ex1_observabilityRank_le :
    Matrix.observabilityRank ex1Net.systemMatrix
      (leaderInputMatrix ({7} : Finset (Fin 8)) (Fin 2) ℝ)ᵀ ≤ 8 :=
  observabilityRank_le_of_dual_equitable ex1Net {7}
    ex1DualPart_isMatrixEquitable ex1DualPart_inDegree_const ex1DualPart_sensor_singleton

end Example1

section Example2

/-- First basis matrix `B_1 = [[1, -1], [0, 2]]` in Example 2 (`0729djhf.tex:393`). -/
def ex2B1 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 (-1) 0 2
/-- Second basis matrix `B_2 = [[0, 1], [-2, 1]]` in Example 2 (`0729djhf.tex:393`). -/
def ex2B2 : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 (-2) 1
/-- Elementary matrix unit `E_{10}` completing `{B_1, B_2}` to a basis of `ℝ^{2×2}`. -/
def ex2E10 : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 1 0
/-- Elementary matrix unit `E_{11}` completing `{B_1, B_2}` to a basis of `ℝ^{2×2}`. -/
def ex2E11 : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 0 1

/-- Explicit coordinate equivalence `Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] (Fin 4 → ℝ)` for Example 2. -/
noncomputable def ex2BasisEquiv : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun M k := match k with
    | 0 => M 0 0 | 1 => M 0 0 + M 0 1
    | 2 => M 1 0 + 2 * (M 0 0 + M 0 1) | 3 => M 1 1 - 2 * M 0 0 - (M 0 0 + M 0 1)
  map_add' M N := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r M := by ext k; fin_cases k <;> simp <;> ring
  invFun c := c 0 • ex2B1 + c 1 • ex2B2 + c 2 • ex2E10 + c 3 • ex2E11
  left_inv M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex2B1, ex2B2, ex2E10, ex2E11] <;> ring
  right_inv c := by
    ext k; fin_cases k <;> simp [ex2B1, ex2B2, ex2E10, ex2E11] <;> ring

/-- Explicit basis `(B_1, B_2, E_{10}, E_{11})` of `Matrix (Fin 2) (Fin 2) ℝ` (`0729djhf.tex:393`).
-/
noncomputable def ex2Basis : Module.Basis (Fin 4) ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  Module.Basis.ofRepr (ex2BasisEquiv.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 4)).symm)

theorem ex2Basis_zero : ex2Basis 0 = ex2B1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex2Basis, ex2BasisEquiv, ex2B1, ex2B2, ex2E10, ex2E11]

theorem ex2Basis_one : ex2Basis 1 = ex2B2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex2Basis, ex2BasisEquiv, ex2B1, ex2B2, ex2E10, ex2E11]

/-- Directed matrix weights in Example 2 (`0729djhf.tex:397-401`). -/
def ex2Adj : Fin 8 → Fin 8 → Matrix (Fin 2) (Fin 2) ℝ
  | 1, 0 => ex2B1 + (2 : ℝ) • ex2B2
  | 2, 0 => ex2B1 + (5 : ℝ) • ex2B2
  | 3, 0 => ex2B1 - ex2B2
  | 1, 3 => (2 : ℝ) • ex2B1 + ex2B2
  | 2, 1 => (2 : ℝ) • ex2B1 - (2 : ℝ) • ex2B2
  | 3, 2 => (2 : ℝ) • ex2B1 + (3 : ℝ) • ex2B2
  | 4, 1 => (3 : ℝ) • ex2B1 + ex2B2
  | 5, 2 => (3 : ℝ) • ex2B1 + (4 : ℝ) • ex2B2
  | 6, 3 => (3 : ℝ) • ex2B1 - ex2B2
  | 4, 6 => ex2B1 + (2 : ℝ) • ex2B2
  | 5, 4 => ex2B1 - (4 : ℝ) • ex2B2
  | 6, 5 => ex2B1 + ex2B2
  | 7, 4 => (4 : ℝ) • ex2B1 + ex2B2
  | 7, 5 => (4 : ℝ) • ex2B1 - (2 : ℝ) • ex2B2
  | 7, 6 => (4 : ℝ) • ex2B1 + (5 : ℝ) • ex2B2
  | _, _ => 0

/-- The 8-node network of Example 2 (`0729djhf.tex:390-407`). -/
def ex2Net : MatrixWeightedNetwork (Fin 8) (Fin 2) where
  adj := ex2Adj
  adj_diag v := by fin_cases v <;> simp [ex2Adj]
  dyn := ex1Dyn
  leaders := {0}

/-- **Example 2 (global EP failure)** (`0729djhf.tex:404`): `π_1` fails `IsMatrixEquitable` for
`ex2Net.adj` because `A_{21} ≠ A_{31}`. -/
theorem ex2_not_isMatrixEquitable : ¬ IsMatrixEquitable ex1Part ex2Net.adj := by
  intro h; have h12 := h 1 2 rfl 0
  rw [sum_fin8_filter, sum_fin8_filter] at h12
  have hent := congrFun (congrFun h12 0) 1
  simp [ex2Net, ex1Part, ex2Adj, ex2B1, ex2B2] at hent

private theorem ex2_layer0_cellSum (r : Fin 8) (c : Fin 4) :
    ∑ t ∈ Finset.univ.filter (fun t ↦ ex1Part t = c), layerWeight ex2Basis ex2Net.adj 0 r t =
      match ex1Part r, c with
      | 1, 0 => 1 | 1, 1 => 2 | 2, 1 => 3 | 2, 2 => 1 | 3, 2 => 12 | _, _ => 0 := by
  rw [sum_fin8_filter]
  fin_cases r <;> fin_cases c <;>
    simp [layerWeight_def, ex2Basis, ex2BasisEquiv, ex2Net, ex1Part, ex2Adj, ex2B1, ex2B2];
    norm_num

/-- **Example 2 (`Theorem 2`)** (`0729djhf.tex:406`): `π_1` is scalar-equitable on Layer 1
(`B_1`, index `0`). -/
theorem ex2_layer0_isScalarLayerEquitable :
    IsScalarLayerEquitable ex1Part (layerWeight ex2Basis ex2Net.adj 0) :=
  fun r s hrs c ↦ by rw [ex2_layer0_cellSum r c, ex2_layer0_cellSum s c, hrs]

/-- Projected matrix weights on `𝒦 = {0}` (`B_1`) satisfy `IsMatrixEquitable` by Theorem 2. -/
theorem ex2_layer0_projected_equitable :
    IsMatrixEquitable ex1Part (layerProjectedAdj ex2Basis ex2Net.adj {0}) :=
  (isMatrixEquitable_layerProjectedAdj_iff ex2Basis ex2Net.adj {0} ex1Part).mpr fun m hm ↦ by
    rw [Finset.mem_singleton] at hm; subst hm; exact ex2_layer0_isScalarLayerEquitable

end Example2

section Example3

/-- First basis matrix `B_1 = I_2` in Example 3 (`0729djhf.tex:413`). -/
def ex3B1 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 1
/-- Second basis matrix `B_2 = [[0, 1], [-1, 0]]` in Example 3 (`0729djhf.tex:413`). -/
def ex3B2 : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 (-1) 0

/-- Matrix weights of the 4-node network in Example 3 (`0729djhf.tex:417-420`). -/
def ex3Adj : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 1, 0 => mat2 1 2 (-2) 1
  | 2, 1 => mat2 1 (-1) 1 1
  | 3, 2 => mat2 2 1 (-1) 2
  | 3, 0 => mat2 0 3 (-3) 0
  | _, _ => 0

/-- The 4-node network of Example 3 (`0729djhf.tex:408-434`). -/
def ex3Net : MatrixWeightedNetwork (Fin 4) (Fin 2) where
  adj := ex3Adj
  adj_diag v := by fin_cases v <;> rfl
  dyn := 0
  leaders := {0}

/-- Layer-1 scalar weights `w^{(1)}` in Example 3 (`0729djhf.tex:417-420`). -/
def ex3W1 : Fin 4 → Fin 4 → ℝ
  | 1, 0 => 1 | 2, 1 => 1 | 3, 2 => 2 | _, _ => 0

/-- Layer-2 scalar weights `w^{(2)}` in Example 3 (`0729djhf.tex:417-420`). -/
def ex3W2 : Fin 4 → Fin 4 → ℝ
  | 1, 0 => 2 | 2, 1 => -1 | 3, 2 => 1 | 3, 0 => 3 | _, _ => 0

private theorem ex3_macroDigraph_ldpDist :
    ldpDist ex3Net.macroDigraph {0} 0 = (0 : ℕ) ∧
      ldpDist ex3Net.macroDigraph {0} 1 = (1 : ℕ) ∧
      ldpDist ex3Net.macroDigraph {0} 2 = (2 : ℕ) ∧
      ldpDist ex3Net.macroDigraph {0} 3 = (1 : ℕ) := by
  have h10 : ex3Net.macroDigraph.Adj 0 1 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 0; simp [ex3Net, ex3Adj] at h
  have h21 : ex3Net.macroDigraph.Adj 1 2 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 0; simp [ex3Net, ex3Adj] at h
  have h30 : ex3Net.macroDigraph.Adj 0 3 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 1; simp [ex3Net, ex3Adj] at h
  have h02 : ¬ ex3Net.macroDigraph.Adj 0 2 := by simp [ex3Net, ex3Adj]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · exact ldpDist_eq_natCast_iff.mpr ⟨.step (.zero (by simp)) h10, fun j hj ↦ by
      rcases j with _ | _ <;> simp at hj ⊢⟩
  · refine ldpDist_eq_natCast_iff.mpr ⟨.step (.step (.zero (by simp)) h10) h21, fun j hj ↦ ?_⟩
    rcases j with _ | _ | _
    · simp
    · rw [reachIn_succ_iff]; rintro ⟨u, hu0, hu2⟩
      rw [reachIn_zero_iff, Finset.mem_singleton] at hu0; subst hu0; exact h02 hu2
    · omega
  · exact ldpDist_eq_natCast_iff.mpr ⟨.step (.zero (by simp)) h30, fun j hj ↦ by
      rcases j with _ | _ <;> simp at hj ⊢⟩

/-- **Example 3 (macroscopic DP)** (`0729djhf.tex:423`): `|π_DP| = 3` (macroscopic bound `6`). -/
theorem ex3_macroDigraph_ldpPartitionCard : ldpPartitionCard ex3Net.macroDigraph {0} = 3 := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := ex3_macroDigraph_ldpDist
  have hmax : ldpMaxDist ex3Net.macroDigraph {0} = 2 :=
    ldpMaxDist_eq_of_forall hd2 fun v _ ↦ by fin_cases v <;> simp [hd0, hd1, hd2, hd3]
  exact congrArg (· + 1) hmax

private theorem ex3_layer1_ldpDist :
    ldpDist (scalarLayerDigraph ex3W1) {0} 0 = (0 : ℕ) ∧
      ldpDist (scalarLayerDigraph ex3W1) {0} 1 = (1 : ℕ) ∧
      ldpDist (scalarLayerDigraph ex3W1) {0} 2 = (2 : ℕ) ∧
      ldpDist (scalarLayerDigraph ex3W1) {0} 3 = (3 : ℕ) := by
  have h10 : (scalarLayerDigraph ex3W1).Adj 0 1 := by simp [ex3W1]
  have h21 : (scalarLayerDigraph ex3W1).Adj 1 2 := by simp [ex3W1]
  have h32 : (scalarLayerDigraph ex3W1).Adj 2 3 := by simp [ex3W1]
  have hreach1 : ¬ ReachIn (scalarLayerDigraph ex3W1) {0} 1 2 := by
    rw [reachIn_succ_iff]; rintro ⟨u, hu0, hu2⟩
    rw [reachIn_zero_iff, Finset.mem_singleton] at hu0; subst hu0; simp [ex3W1] at hu2
  refine ⟨by simp, ?_, ?_, ?_⟩
  · exact ldpDist_eq_natCast_iff.mpr ⟨.step (.zero (by simp)) h10, fun j hj ↦ by
      rcases j with _ | _ <;> simp at hj ⊢⟩
  · refine ldpDist_eq_natCast_iff.mpr ⟨.step (.step (.zero (by simp)) h10) h21, fun j hj ↦ ?_⟩
    rcases j with _ | _ | _; · simp
    · exact hreach1
    · omega
  · refine ldpDist_eq_natCast_iff.mpr
      ⟨.step (.step (.step (.zero (by simp)) h10) h21) h32, fun j hj ↦ ?_⟩
    rcases j with _ | _ | _ | _; · simp
    · rw [reachIn_succ_iff]; rintro ⟨u, hu0, hu3⟩
      rw [reachIn_zero_iff, Finset.mem_singleton] at hu0; subst hu0; simp [ex3W1] at hu3
    · rw [reachIn_succ_iff]; rintro ⟨u, hu1, hu3⟩
      fin_cases u <;> simp [ex3W1] at hu3; exact hreach1 hu1
    · omega

/-- **Example 3 (Layer 1 LDP)** (`0729djhf.tex:428`): `|π_LDP^{(1)}| = 4`. -/
theorem ex3_layer1_ldpPartitionCard : ldpPartitionCard (scalarLayerDigraph ex3W1) {0} = 4 := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := ex3_layer1_ldpDist
  have hmax : ldpMaxDist (scalarLayerDigraph ex3W1) {0} = 3 :=
    ldpMaxDist_eq_of_forall hd3 fun v _ ↦ by fin_cases v <;> simp [hd0, hd1, hd2, hd3]
  exact congrArg (· + 1) hmax

/-- **Example 3 (Layer 2 LDP)** (`0729djhf.tex:429`): `|π_LDP^{(2)}| = 3`. -/
theorem ex3_layer2_ldpPartitionCard : ldpPartitionCard (scalarLayerDigraph ex3W2) {0} = 3 := by
  have heq : scalarLayerDigraph ex3W2 = ex3Net.macroDigraph := by
    ext u v
    simp only [scalarLayerDigraph_adj, MatrixWeightedNetwork.macroDigraph_adj, ne_eq]
    fin_cases u <;> fin_cases v <;>
      simp only [ex3W2, ex3Net, ex3Adj, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        not_true_eq_false] <;>
      (refine iff_of_true (by norm_num) fun h0 ↦ ?_; first
        | have h : (1 : ℝ) = 0 := congrFun (congrFun h0 0) 0; norm_num at h
        | have h : (2 : ℝ) = 0 := congrFun (congrFun h0 0) 0; norm_num at h
        | have h : (3 : ℝ) = 0 := congrFun (congrFun h0 0) 1; norm_num at h)
  rw [heq]; exact ex3_macroDigraph_ldpPartitionCard

/-- **Example 3 (`Theorem 3` tightness)** (`0729djhf.tex:431-433`):
`|π_LDP^{(1)}| + |π_LDP^{(2)}| = 4 + 3 = 7 > 6 = 2 * |π_DP|`. -/
theorem ex3_ldp_strictly_tighter :
    ldpPartitionCard (scalarLayerDigraph ex3W1) {0} +
        ldpPartitionCard (scalarLayerDigraph ex3W2) {0} = 7 ∧
      2 * ldpPartitionCard ex3Net.macroDigraph {0} <
        ldpPartitionCard (scalarLayerDigraph ex3W1) {0} +
          ldpPartitionCard (scalarLayerDigraph ex3W2) {0} := by
  rw [ex3_layer1_ldpPartitionCard, ex3_layer2_ldpPartitionCard, ex3_macroDigraph_ldpPartitionCard]
  decide

end Example3

section Example4

/-- Target partition `π_4 = {{v_1}, {v_2, v_3}, {v_4}}` in Example 4 (`0729djhf.tex:438`). -/
def ex4Part : Fin 4 → Fin 3
  | 0 => 0
  | 1 | 2 => 1
  | 3 => 2

/-- Numerical edge weights in Example 4 (`0729djhf.tex:444`). -/
def ex4Adj : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 1, 0 => mat2 1 0 0 1
  | 2, 0 => mat2 1 1 0 1
  | 3, 0 => mat2 0 (-1) 0 0
  | _, _ => 0

/-- Optimal projection vector `p_1 = [1, 0, 0, 0]^T` in Example 4 (`0729djhf.tex:450`). -/
def ex4P1 : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0

private theorem ex4_intersectionMatrix_entry (p : Fin 2 × Fin 2)
    (q : { q : (Fin 4 × Fin 4) × Fin 3 // ex4Part q.1.1 = ex4Part q.1.2 } ⊕
      { e : Fin 4 × Fin 4 // e ∈ ({(0, 3)} : Finset (Fin 4 × Fin 4)) }) :
    p ≠ (0, 1) → intersectionMatrix ex4Adj ex4Part {(0, 3)} p q = 0 := by
  intro hp
  rcases q with ⟨⟨⟨r, s⟩, c⟩, hrs⟩ | ⟨⟨u, v⟩, he⟩
  · simp only [intersectionMatrix_apply_inl, symDiffMatrix_apply, sum_fin4_filter]
    fin_cases r <;> fin_cases s <;> simp [ex4Part] at hrs <;>
      fin_cases c <;> fin_cases p <;> simp at hp <;> simp [ex4Part, ex4Adj]
  · simp only [Finset.mem_singleton] at he; cases he
    simp only [intersectionMatrix_apply_inr, shortcutMatrix_apply]
    fin_cases p <;> simp at hp <;> simp [ex4Adj]

/-- **Example 4 (`Theorem 4` rank)** (`0729djhf.tex:450`): `rank(H) = 1 < 4`. -/
theorem ex4_intersectionMatrix_rank :
    (intersectionMatrix ex4Adj ex4Part {(0, 3)}).rank = 1 ∧
      (intersectionMatrix ex4Adj ex4Part {(0, 3)}).rank < 4 := by
  classical
  set H := intersectionMatrix ex4Adj ex4Part {(0, 3)}
  let u₀ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 1 else 0
  have hle : H.rank ≤ 1 := by
    have hrange : LinearMap.range H.mulVecLin ≤ Submodule.span ℝ ({u₀} : Set _) := by
      rintro y ⟨x, rfl⟩; rw [Submodule.mem_span_singleton]
      refine ⟨(H *ᵥ x) (0, 1), ?_⟩
      ext p; by_cases hp : p = (0, 1)
      · subst hp; simp [u₀]
      · simp only [Pi.smul_apply, smul_eq_mul, u₀, hp, ↓reduceIte, mul_zero,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        symm; exact Finset.sum_eq_zero fun q _ ↦ by
          have hent : H p q = 0 := ex4_intersectionMatrix_entry p q hp
          rw [hent, zero_mul]
    calc
      H.rank = Module.finrank ℝ (LinearMap.range H.mulVecLin) := rfl
      _ ≤ Module.finrank ℝ (Submodule.span ℝ ({u₀} : Set _)) := Submodule.finrank_mono hrange
      _ ≤ ({u₀} : Set _).toFinset.card := finrank_span_le_card _
      _ = 1 := by simp
  have hge : 1 ≤ H.rank := by
    let q₀ : { q : (Fin 4 × Fin 4) × Fin 3 // ex4Part q.1.1 = ex4Part q.1.2 } ⊕
        { e : Fin 4 × Fin 4 // e ∈ ({(0, 3)} : Finset (Fin 4 × Fin 4)) } :=
      Sum.inr ⟨(0, 3), by simp⟩
    let v : Fin 1 → (Fin 2 × Fin 2 → ℝ) := fun _ ↦ H *ᵥ Pi.single q₀ 1
    refine finrank_ge_of_li v _ (by rintro _ ⟨_, rfl⟩; exact ⟨Pi.single q₀ 1, rfl⟩) ?_
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    have h01 : c 0 = 0 := by simpa [v, H, q₀, ex4Adj] using congrFun hc (0, 1)
    exact h01
  exact ⟨le_antisymm hle hge, by omega⟩

/-- **Example 4 (`Theorem 4` left null-space)** (`0729djhf.tex:450-452`): `p_1 ≠ 0` and
`Hᵀ *ᵥ p_1 = 0`. -/
theorem ex4_p1_mem_leftNull :
    ex4P1 ≠ 0 ∧ (intersectionMatrix ex4Adj ex4Part {(0, 3)})ᵀ *ᵥ ex4P1 = 0 := by
  refine ⟨fun h0 ↦ by have h := congrFun h0 (0, 0); simp [ex4P1] at h, ?_⟩
  rw [transpose_mulVec_intersectionMatrix_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · intro r s hrs c; simp only [sum_fin4_filter]
    fin_cases r <;> fin_cases s <;> simp [ex4Part] at hrs <;>
      fin_cases c <;> simp [ex4Part, ex4Adj, dotProduct, ex4P1]
  · intro e he; simp only [Finset.mem_singleton] at he; subst he
    simp [ex4Adj, dotProduct, ex4P1]

/-- 6-parameter symbolic pattern adjacency matrix `A_bar(λ)` in Example 4 (`0729djhf.tex:456`). -/
noncomputable def ex4PatAdj : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 6) ℝ)
  | 1, 0 => mat2 (MvPolynomial.X 0) 0 0 (MvPolynomial.X 1)
  | 2, 0 => mat2 (MvPolynomial.X 2) (MvPolynomial.X 3) 0 (MvPolynomial.X 4)
  | 3, 0 => mat2 0 (MvPolynomial.X 5) 0 0
  | _, _ => 0

private theorem ex4Pat_entry_one_zero (lam : Fin 6 → ℝ) (q) :
    (intersectionMatrix ex4PatAdj ex4Part {(0, 3)}).map (MvPolynomial.eval lam) (1, 0) q = 0 := by
  rw [intersectionMatrix_map (MvPolynomial.eval lam)]
  rcases q with ⟨⟨⟨r, s⟩, c⟩, hrs⟩ | ⟨⟨u, v⟩, he⟩
  · simp only [intersectionMatrix_apply_inl, symDiffMatrix_apply, sum_fin4_filter]
    fin_cases r <;> fin_cases s <;> simp [ex4Part] at hrs <;>
      fin_cases c <;> simp [ex4Part, ex4PatAdj]
  · simp only [Finset.mem_singleton] at he; cases he; simp [ex4PatAdj]

private theorem ex4Pat_entry_proportional (lam : Fin 6 → ℝ) (q) :
    (lam 0 - lam 2) *
        (intersectionMatrix ex4PatAdj ex4Part {(0, 3)}).map (MvPolynomial.eval lam) (1, 1) q =
      (lam 1 - lam 4) *
        (intersectionMatrix ex4PatAdj ex4Part {(0, 3)}).map (MvPolynomial.eval lam) (0, 0) q := by
  rw [intersectionMatrix_map (MvPolynomial.eval lam)]
  rcases q with ⟨⟨⟨r, s⟩, c⟩, hrs⟩ | ⟨⟨u, v⟩, he⟩
  · simp only [intersectionMatrix_apply_inl, symDiffMatrix_apply, sum_fin4_filter]
    fin_cases r <;> fin_cases s <;> simp [ex4Part] at hrs <;>
      fin_cases c <;> simp [ex4Part, ex4PatAdj] <;> ring
  · simp only [Finset.mem_singleton] at he; cases he; simp [ex4PatAdj]

/-- **Example 4 (`Theorem 5` generic rank)** (`0729djhf.tex:460-463`): `g-rank(H_bar) = 2 < 4`. -/
theorem ex4_genericRank_eq_two :
    genericRank (intersectionMatrix ex4PatAdj ex4Part {(0, 3)}) = 2 ∧
      genericRank (intersectionMatrix ex4PatAdj ex4Part {(0, 3)}) < 4 := by
  set H_pat := intersectionMatrix ex4PatAdj ex4Part {(0, 3)}
  have hle : genericRank H_pat ≤ 2 := by
    refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun lam ↦ ?_)
    set M := H_pat.map (MvPolynomial.eval lam)
    have h10 : ∀ q, M (1, 0) q = 0 := ex4Pat_entry_one_zero lam
    let e00 : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    let e01 : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 1 else 0
    let e11 : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (1, 1) then 1 else 0
    by_cases h02 : lam 0 - lam 2 = 0
    · have h00 : ∀ q, M (0, 0) q = 0 := by
        intro q; dsimp only [M, H_pat]; rw [intersectionMatrix_map (MvPolynomial.eval lam)]
        rcases q with ⟨⟨⟨r, s⟩, c⟩, hrs⟩ | ⟨⟨u, v⟩, he⟩
        · simp only [intersectionMatrix_apply_inl, symDiffMatrix_apply, sum_fin4_filter]
          fin_cases r <;> fin_cases s <;> simp [ex4Part] at hrs <;>
            fin_cases c <;> simp [ex4Part, ex4PatAdj] <;> linarith
        · simp only [Finset.mem_singleton] at he; cases he; simp [ex4PatAdj]
      refine rank_le_two_of_span_pair M e01 e11 fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hy
        rw [Submodule.mem_span_pair]; refine ⟨(M *ᵥ x) (0, 1), (M *ᵥ x) (1, 1), ?_⟩
        ext p; fin_cases p <;> simp [e01, e11, Matrix.mulVec, dotProduct, h00, h10]
    · set α : ℝ := (lam 1 - lam 4) / (lam 0 - lam 2)
      have hprop : ∀ q, M (1, 1) q = α * M (0, 0) q := fun q ↦ by
        have hp := ex4Pat_entry_proportional lam q; dsimp only [α, M, H_pat] at hp ⊢
        rw [div_mul_eq_mul_div, eq_div_iff h02, mul_comm]; exact hp
      refine rank_le_two_of_span_pair M (e00 + α • e11) e01 fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hy
        rw [Submodule.mem_span_pair]; refine ⟨(M *ᵥ x) (0, 0), (M *ᵥ x) (0, 1), ?_⟩
        ext p; fin_cases p
        · simp [e00, e01, e11]
        · simp [e00, e01, e11]
        · simp [e00, e01, e11, Matrix.mulVec, dotProduct, h10]
        · suffices (∑ q, M (0, 0) (Sum.inl q) * x (Sum.inl q) +
              M (0, 0) (Sum.inr default) * x (Sum.inr default)) * α =
              ∑ q, α * M (0, 0) (Sum.inl q) * x (Sum.inl q) +
                α * M (0, 0) (Sum.inr default) * x (Sum.inr default) by
            simpa [e00, e01, e11, Matrix.mulVec, dotProduct, hprop]
          have hsum : (∑ q, M (0, 0) (Sum.inl q) * x (Sum.inl q)) * α =
              ∑ q, α * M (0, 0) (Sum.inl q) * x (Sum.inl q) := by
            dsimp only [M, H_pat]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
          rw [add_mul, hsum]; ring
  have hge : 2 ≤ genericRank H_pat := by
    let lam₀ : Fin 6 → ℝ := fun k ↦ if k = 0 ∨ k = 5 then 1 else 0
    set M₀ := H_pat.map (MvPolynomial.eval lam₀)
    let q₁ : { q : (Fin 4 × Fin 4) × Fin 3 // ex4Part q.1.1 = ex4Part q.1.2 } ⊕
        { e : Fin 4 × Fin 4 // e ∈ ({(0, 3)} : Finset (Fin 4 × Fin 4)) } :=
      Sum.inl ⟨((1, 2), 0), rfl⟩
    let q₂ : { q : (Fin 4 × Fin 4) × Fin 3 // ex4Part q.1.1 = ex4Part q.1.2 } ⊕
        { e : Fin 4 × Fin 4 // e ∈ ({(0, 3)} : Finset (Fin 4 × Fin 4)) } :=
      Sum.inr ⟨(0, 3), by simp⟩
    let v : Fin 2 → (Fin 2 × Fin 2 → ℝ) := fun i ↦
      if i = 0 then M₀ *ᵥ Pi.single q₁ 1 else M₀ *ᵥ Pi.single q₂ 1
    have hv_mem : Set.range v ⊆ LinearMap.range M₀.mulVecLin := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact ⟨Pi.single q₁ 1, rfl⟩
      · exact ⟨Pi.single q₂ 1, rfl⟩
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h00 : c 0 * M₀ (0, 0) q₁ + c 1 * M₀ (0, 0) q₂ = 0 := by
        simpa [Fin.sum_univ_two, v, Matrix.mulVec_single_one] using congrFun hc (0, 0)
      have h01 : c 0 * M₀ (0, 1) q₁ + c 1 * M₀ (0, 1) q₂ = 0 := by
        simpa [Fin.sum_univ_two, v, Matrix.mulVec_single_one] using congrFun hc (0, 1)
      dsimp only [M₀, H_pat, q₁, q₂] at h00 h01
      rw [intersectionMatrix_map (MvPolynomial.eval lam₀),
        intersectionMatrix_apply_inl, intersectionMatrix_apply_inr,
        symDiffMatrix_apply, shortcutMatrix_apply, sum_fin4_filter, sum_fin4_filter] at h00 h01
      simp [ex4Part, ex4PatAdj, lam₀] at h00 h01
      intro i; fin_cases i
      · simpa using h00
      · simpa using h01
    exact (finrank_ge_of_li v _ hv_mem hv_li).trans (rank_map_eval_le_genericRank H_pat lam₀)
  exact ⟨le_antisymm hle hge, by omega⟩

end Example4

section Example5

/-- Macroscopic 4-node directed graph in Example 5 (`0729djhf.tex:472-474`) with edges
`(0, 1), (0, 2), (1, 2), (0, 3), (2, 3)`. -/
def ex5Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Decidable adjacency instance for `ex5Digraph`. -/
local instance instDecidableRelEx5Digraph : DecidableRel ex5Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3)))

/-- Structural pattern labels `a_1, a_2, a_3, a_4` (`0, 1, 2, 3 : Fin 4`) on incoming edges of
`ex5Digraph` (`0729djhf.tex:472-474`). -/
def ex5Pat : Fin 4 → Fin 4 → Fin 4
  | 1, 0 | 2, 0 => 0
  | 2, 1 => 1
  | 3, 0 => 2
  | 3, 2 => 3
  | _, _ => 0

/-- Spanning backbone digraph obtained by removing the shortcut arc `(0, 3)`. -/
def ex5Backbone : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

/-- Decidable adjacency instance for `ex5Backbone`. -/
local instance instDecidableRelEx5Backbone : DecidableRel ex5Backbone.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)))

private theorem ex5_wlSameColor_one_eq (u v : Fin 4)
    (h : wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 1 u v) : u = v := by
  have hne01 : ¬ wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 1 0 1 := fun hh ↦ by
    have h0 := hh.1; simp at h0
  have hne02 : ¬ wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 1 0 2 := fun hh ↦ by
    have h0 := hh.1; simp at h0
  have hne03 : ¬ wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 1 0 3 := fun hh ↦ by
    have h0 := hh.1; simp at h0
  have hne12 : ¬ wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 1 1 2 := by
    intro hh; have hc := hh.2 1 1
    have hs1 : {w : Fin 4 | ex5Digraph.Adj w 1 ∧ ex5Pat 1 w = 1 ∧
        wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 0 w 1} = (∅ : Finset (Fin 4)) := by
      ext w; fin_cases w <;> simp [ex5Digraph, ex5Pat]
    have hs2 : {w : Fin 4 | ex5Digraph.Adj w 2 ∧ ex5Pat 2 w = 1 ∧
        wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 0 w 1} = ({1} : Finset (Fin 4)) := by
      ext w; fin_cases w <;> simp [ex5Digraph, ex5Pat]
    rw [hs1, hs2, Set.ncard_coe_finset, Set.ncard_coe_finset] at hc; simp at hc
  have hne13 : ¬ wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 1 1 3 := by
    intro hh; have hc := hh.2 0 0
    have hs1 : {w : Fin 4 | ex5Digraph.Adj w 1 ∧ ex5Pat 1 w = 0 ∧
        wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 0 w 0} = ({0} : Finset (Fin 4)) := by
      ext w; fin_cases w <;> simp [ex5Digraph, ex5Pat]
    have hs3 : {w : Fin 4 | ex5Digraph.Adj w 3 ∧ ex5Pat 3 w = 0 ∧
        wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 0 w 0} = (∅ : Finset (Fin 4)) := by
      ext w; fin_cases w <;> simp [ex5Digraph, ex5Pat]
    rw [hs1, hs3, Set.ncard_coe_finset, Set.ncard_coe_finset] at hc; simp at hc
  have hne23 : ¬ wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 1 2 3 := by
    intro hh; have hc := hh.2 0 0
    have hs2 : {w : Fin 4 | ex5Digraph.Adj w 2 ∧ ex5Pat 2 w = 0 ∧
        wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 0 w 0} = ({0} : Finset (Fin 4)) := by
      ext w; fin_cases w <;> simp [ex5Digraph, ex5Pat]
    have hs3 : {w : Fin 4 | ex5Digraph.Adj w 3 ∧ ex5Pat 3 w = 0 ∧
        wlSameColor ({0} : Set (Fin 4)) ex5Digraph ex5Pat 0 w 0} = (∅ : Finset (Fin 4)) := by
      ext w; fin_cases w <;> simp [ex5Digraph, ex5Pat]
    rw [hs2, hs3, Set.ncard_coe_finset, Set.ncard_coe_finset] at hc; simp at hc
  have eqv := wlSameColor_equivalence ({0} : Set (Fin 4)) ex5Digraph ex5Pat 1
  fin_cases u <;> fin_cases v <;> first
    | rfl | exact absurd h hne01 | exact absurd h hne02 | exact absurd h hne03
    | exact absurd h hne12 | exact absurd h hne13 | exact absurd h hne23
    | exact absurd (eqv.symm h) hne01 | exact absurd (eqv.symm h) hne02
    | exact absurd (eqv.symm h) hne03 | exact absurd (eqv.symm h) hne12
    | exact absurd (eqv.symm h) hne13 | exact absurd (eqv.symm h) hne23

/-- **Example 5 (`t = 0`)** (`0729djhf.tex:467`): initial leader/follower partition has `2` classes.
-/
theorem ex5_wlClassCount_zero : wlClassCount {0} ex5Digraph ex5Pat 0 = 2 := by
  let c0 := wlColorIter {0} ex5Digraph ex5Pat 0
  have himg : wlColorSet {0} ex5Digraph ex5Pat 0 = {c0 0, c0 1} := by decide
  exact (congrArg Finset.card himg).trans (Finset.card_pair (by decide))

/-- **Example 5 (`t = 1`)** (`0729djhf.tex:476`): lossless WL refinement on `ex5Digraph` separates
all `4` vertices (`4` color classes). -/
theorem ex5_wlClassCount_one : wlClassCount {0} ex5Digraph ex5Pat 1 = 4 := by
  have hinj : Function.Injective (wlColorIter {0} ex5Digraph ex5Pat 1) := by
    intro u v h
    have hs := (wlColorIter_eq_iff_wlSameColor {0} ex5Digraph ex5Pat 1 u v).mp h
    have hcoe : (({0} : Finset (Fin 4)) : Set (Fin 4)) = ({0} : Set (Fin 4)) := by simp
    rw [hcoe] at hs; exact ex5_wlSameColor_one_eq u v hs
  exact (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_fin 4)

/-- **Example 5 (`Theorem 6` stabilization)** (`0729djhf.tex:478`): WL refinement stabilizes at
`T = 1`. -/
theorem ex5_wlStabilized_one : wlStabilized ({0} : Set (Fin 4)) ex5Digraph ex5Pat 1 := by
  intro u v huv; obtain rfl := ex5_wlSameColor_one_eq u v huv
  exact (wlSameColor_equivalence ({0} : Set (Fin 4)) ex5Digraph ex5Pat 2).refl u

/-- **Example 5 (`t = 2`)** (`0729djhf.tex:478`): the class count remains `4` at step `2`. -/
theorem ex5_wlClassCount_two : wlClassCount {0} ex5Digraph ex5Pat 2 = 4 := by
  rw [wlClassCount_eq_wlNumClasses]
  have hstab := (wlNumClasses_eq_iff_wlStabilized ({0} : Set (Fin 4)) ex5Digraph ex5Pat 1).mpr
    ex5_wlStabilized_one
  change wlNumClasses (({0} : Finset (Fin 4)) : Set (Fin 4)) ex5Digraph ex5Pat (1 + 1) = 4
  have hcoe : (({0} : Finset (Fin 4)) : Set (Fin 4)) = ({0} : Set (Fin 4)) := by simp
  rw [hcoe, hstab, ← hcoe, ← wlClassCount_eq_wlNumClasses]; exact ex5_wlClassCount_one

private theorem ex5Backbone_edist_three :
    macroEdist ({0} : Set (Fin 4)) ex5Backbone 3 = (2 : ℕ) := by
  have hcoe : (({0} : Finset (Fin 4)) : Set (Fin 4)) = ({0} : Set (Fin 4)) := by simp
  rw [← hcoe, ← bfsEDist_eq_some_iff_macroEdist]; decide

/-- **Example 5 (backbone shortcut)** (`0729djhf.tex:480`): `(0, 3)` is a backbone shortcut relative
to `ex5Backbone`. -/
theorem ex5_mem_backboneShortcuts :
    (0, 3) ∈ backboneShortcuts ({0} : Set (Fin 4)) ex5Backbone ex5Digraph := by
  refine ⟨by simp [ex5Digraph], ?_⟩
  have he0 : macroEdist ({0} : Set (Fin 4)) ex5Backbone 0 = 0 := by
    change (⨅ l ∈ ({0} : Set (Fin 4)), ex5Backbone.edist l 0) = 0; simp [Digraph.edist_self]
  rw [he0, ex5Backbone_edist_three]; decide

/-- **Example 5 (deletion shortcut)** (`0729djhf.tex:480`): deleting `(0, 3)` increases the shortest
path distance from `{0}` to `3` from `1` to `2`. -/
theorem ex5_isShortcutEdge : IsShortcutEdge ({0} : Set (Fin 4)) ex5Digraph 0 3 := by
  refine ⟨by simp [ex5Digraph], ?_⟩
  have he0 : macroEdist ({0} : Set (Fin 4)) ex5Digraph 0 = 0 := by
    change (⨅ l ∈ ({0} : Set (Fin 4)), ex5Digraph.edist l 0) = 0; simp [Digraph.edist_self]
  have hdel : ex5Digraph \ ⟨fun x y ↦ x = 0 ∧ y = 3⟩ = ex5Backbone := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [ex5Digraph, ex5Backbone]
  rw [he0, hdel, ex5Backbone_edist_three]; decide

end Example5

section ErrataCounterexamples

/-- First Frobenius-orthogonal basis matrix `B_1 = diag(1, 1)` for Theorem 3. -/
def errThm3B1 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 1
/-- Second Frobenius-orthogonal basis matrix `B_2 = diag(1, -1)` for Theorem 3. -/
def errThm3B2 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 (-1)

/-- Coordinate equivalence expanding `Matrix (Fin 2) (Fin 2) ℝ` in `{B_1, B_2, E_{01}, E_{10}}`. -/
noncomputable def errThm3BasisEquiv : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun M k := match k with
    | 0 => (M 0 0 + M 1 1) / 2 | 1 => (M 0 0 - M 1 1) / 2 | 2 => M 0 1 | 3 => M 1 0
  map_add' M N := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r M := by ext k; fin_cases k <;> simp <;> ring
  invFun c := c 0 • errThm3B1 + c 1 • errThm3B2 + c 2 • mat2 0 1 0 0 + c 3 • mat2 0 0 1 0
  left_inv M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [errThm3B1, errThm3B2] <;> ring
  right_inv c := by ext k; fin_cases k <;> simp [errThm3B1, errThm3B2]; ring

/-- Basis of `Matrix (Fin 2) (Fin 2) ℝ` whose first two elements are `B_1` and `B_2`. -/
noncomputable def errThm3Basis : Module.Basis (Fin 4) ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  Module.Basis.ofRepr (errThm3BasisEquiv.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 4)).symm)

/-- 2-node network (`v_1` leader, `v_2` follower, `A = 0`) with `A_{21} = B_1 + B_2 = diag(2, 0)`.
-/
def errThm3Net : MatrixWeightedNetwork (Fin 2) (Fin 2) where
  adj i j := if i = 1 ∧ j = 0 then errThm3B1 + errThm3B2 else 0
  adj_diag v := by fin_cases v <;> rfl
  dyn := 0
  leaders := {0}

/-- `errThm3B1` and `errThm3B2` are orthogonal under the Frobenius inner product. -/
theorem errThm3_frobenius_orthogonal :
    ∑ a : Fin 2, ∑ b : Fin 2, errThm3B1 a b * errThm3B2 a b = 0 := by
  simp [errThm3B1, errThm3B2]

private def errThm3ArcDigraph : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

private theorem errThm3ArcDigraph_ldpPartitionCard :
    ldpPartitionCard errThm3ArcDigraph {0} = 2 := by
  have hd0 : ldpDist errThm3ArcDigraph {0} 0 = (0 : ℕ) := by simp
  have hd1 : ldpDist errThm3ArcDigraph {0} 1 = (1 : ℕ) :=
    ldpDist_eq_natCast_iff.mpr ⟨.step (.zero (by simp)) ⟨rfl, rfl⟩, fun j hj ↦ by
      rcases j with _ | _ <;> simp at hj ⊢⟩
  have hmax : ldpMaxDist errThm3ArcDigraph {0} = 1 :=
    ldpMaxDist_eq_of_forall hd1 fun v _ ↦ by fin_cases v <;> simp [hd0, hd1]
  exact congrArg (· + 1) hmax

/-- **Erratum 1 (`Theorem 3` counterexample)** (`0729djhf.tex:179-183`):
`ldpPartitionCard G₁ {0} + ldpPartitionCard G₂ {0} = 4`, yet
`Module.finrank ℝ errThm3Net.controllableSubspace = 3 < 4`. -/
theorem errThm3_counterexample :
    ldpPartitionCard (scalarLayerDigraph (layerWeight errThm3Basis errThm3Net.adj 0)) {0} +
        ldpPartitionCard (scalarLayerDigraph (layerWeight errThm3Basis errThm3Net.adj 1)) {0} = 4 ∧
      Module.finrank ℝ errThm3Net.controllableSubspace = 3 ∧
      Module.finrank ℝ errThm3Net.controllableSubspace < 4 := by
  have hG0 :
      scalarLayerDigraph (layerWeight errThm3Basis errThm3Net.adj 0) = errThm3ArcDigraph := by
    ext u v; fin_cases u <;> fin_cases v <;>
      simp [errThm3ArcDigraph, layerWeight_def, errThm3Basis, errThm3BasisEquiv,
        errThm3Net, errThm3B1, errThm3B2]
  have hG1 :
      scalarLayerDigraph (layerWeight errThm3Basis errThm3Net.adj 1) = errThm3ArcDigraph := by
    ext u v; fin_cases u <;> fin_cases v <;>
      simp [errThm3ArcDigraph, layerWeight_def, errThm3Basis, errThm3BasisEquiv,
        errThm3Net, errThm3B1, errThm3B2]
  have hiter : ∀ (k : ℕ) (u : {v : Fin 2 // v ∈ errThm3Net.leaders} × Fin 2 → ℝ),
      ((errThm3Net.systemMatrix ^ k * leaderInputMatrix errThm3Net.leaders (Fin 2) ℝ) *ᵥ u) (1, 1) =
        0 := by
    intro k u; induction k with
    | zero =>
      simp only [pow_zero, Matrix.one_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hl : l.1 = 0 := Finset.mem_singleton.mp l.2; simp [hl]
    | succ k _ =>
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [errThm3Net, MatrixWeightedNetwork.inDegree_def, errThm3B1, errThm3B2]
  let proj11 : (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1, 1)
  have hsub : errThm3Net.controllableSubspace ≤ LinearMap.ker proj11 := by
    rw [errThm3Net.controllableSubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_; rintro _ ⟨u, rfl⟩; exact LinearMap.mem_ker.mpr (hiter k u)
  have hle : Module.finrank ℝ errThm3Net.controllableSubspace ≤ 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker proj11
    rw [LinearMap.range_eq_top.mpr (fun r ↦ ⟨fun _ ↦ r, rfl⟩), finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at hrn
    simp at hrn; exact (Submodule.finrank_mono hsub).trans_eq (by omega)
  let v : Fin 3 → (Fin 2 × Fin 2 → ℝ) := fun i ↦ match i with
    | 0 => Pi.single (0, 0) 1 | 1 => Pi.single (0, 1) 1 | 2 => Pi.single (1, 0) 2
  have hv_mem : Set.range v ⊆ errThm3Net.controllableSubspace := by
    rintro _ ⟨i, rfl⟩; rw [errThm3Net.controllableSubspace_eq_reachableSubmodule]
    fin_cases i
    · have h0 := Matrix.pow_mul_mulVec_mem_reachableSubmodule errThm3Net.systemMatrix
        (leaderInputMatrix errThm3Net.leaders (Fin 2) ℝ) 0 (fun l ↦ if l.2 = 0 then (1 : ℝ) else 0)
      have heq : ((errThm3Net.systemMatrix ^ 0 *
          leaderInputMatrix errThm3Net.leaders (Fin 2) ℝ) *ᵥ
          fun l ↦ if l.2 = 0 then (1 : ℝ) else 0) = v 0 := by
        ext ⟨a, b⟩; simp only [Matrix.mulVec, dotProduct, pow_zero, Matrix.one_mul,
          Fintype.sum_prod_type, Fin.sum_univ_two]
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · fin_cases a <;> fin_cases b <;> simp [v, errThm3Net]
        · intro x _ hx; exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      exact heq ▸ h0
    · have h1 := Matrix.pow_mul_mulVec_mem_reachableSubmodule errThm3Net.systemMatrix
        (leaderInputMatrix errThm3Net.leaders (Fin 2) ℝ) 0 (fun l ↦ if l.2 = 1 then (1 : ℝ) else 0)
      have heq : ((errThm3Net.systemMatrix ^ 0 *
          leaderInputMatrix errThm3Net.leaders (Fin 2) ℝ) *ᵥ
          fun l ↦ if l.2 = 1 then (1 : ℝ) else 0) = v 1 := by
        ext ⟨a, b⟩; simp only [Matrix.mulVec, dotProduct, pow_zero, Matrix.one_mul,
          Fintype.sum_prod_type, Fin.sum_univ_two]
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · fin_cases a <;> fin_cases b <;> simp [v, errThm3Net]
        · intro x _ hx; exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      exact heq ▸ h1
    · have h2 := Matrix.pow_mul_mulVec_mem_reachableSubmodule errThm3Net.systemMatrix
        (leaderInputMatrix errThm3Net.leaders (Fin 2) ℝ) 1 (fun l ↦ if l.2 = 0 then (1 : ℝ) else 0)
      have heq : ((errThm3Net.systemMatrix ^ 1 *
          leaderInputMatrix errThm3Net.leaders (Fin 2) ℝ) *ᵥ
          fun l ↦ if l.2 = 0 then (1 : ℝ) else 0) = v 2 := by
        ext ⟨a, b⟩; simp only [Matrix.mulVec, dotProduct, pow_one, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two]
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · fin_cases a <;> fin_cases b <;>
            simp [v, errThm3Net, MatrixWeightedNetwork.inDegree_def, errThm3B1, errThm3B2];
            norm_num
        · intro x _ hx; exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      exact heq ▸ h2
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h00 := congrFun hc (0, 0); have h01 := congrFun hc (0, 1); have h10 := congrFun hc (1, 0)
    simp [Fin.sum_univ_three, v] at h00 h01 h10
    intro i; fin_cases i <;> simp [h00, h01, h10]
  have hfr : Module.finrank ℝ errThm3Net.controllableSubspace = 3 :=
    le_antisymm hle (finrank_ge_of_li v _ hv_mem hv_li)
  rw [hG0, hG1, errThm3ArcDigraph_ldpPartitionCard, hfr]; decide

/-- 4-node directed graph `E = {(0,1), (1,2), (2,3), (0,3)}` for the Algorithm 1 Step 4
counterexample (`0729djhf.tex:268-276`, `480`). -/
def errAlg1Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)

/-- Decidable adjacency instance for `errAlg1Digraph`. -/
local instance instDecidableRelErrAlg1Digraph : DecidableRel errAlg1Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)))

/-- **Erratum 2 (`Algorithm 1` Step 4 counterexample)** (`0729djhf.tex:268-276`, `480`):
on `E = {(0,1), (1,2), (2,3), (0,3)}`, `bfsDist {0} G 3 = 1 ≤ bfsDist {0} G 0 + 1` and the Step 4
shortcut set `{e | G.Adj e.1 e.2 ∧ bfsDist {0} G e.2 > bfsDist {0} G e.1 + 1}` is empty. -/
theorem errAlg1_shortcuts_eq_empty :
    bfsDist ({0} : Finset (Fin 4)) errAlg1Digraph 3 = 1 ∧
      bfsDist ({0} : Finset (Fin 4)) errAlg1Digraph 3 ≤
        bfsDist ({0} : Finset (Fin 4)) errAlg1Digraph 0 + 1 ∧
      {e : Fin 4 × Fin 4 | errAlg1Digraph.Adj e.1 e.2 ∧
        bfsDist ({0} : Finset (Fin 4)) errAlg1Digraph e.2 >
          bfsDist ({0} : Finset (Fin 4)) errAlg1Digraph e.1 + 1} = ∅ := by
  let L0 : Finset (Fin 4) := {0}
  have hd0 : bfsDist L0 errAlg1Digraph 0 = 0 := by
    rw [bfsDist_eq_macroDist]
    change (⨅ l ∈ (L0 : Set (Fin 4)), errAlg1Digraph.edist l 0).toNat = 0
    simp [L0, Digraph.edist_self]
  have hd3 : bfsDist L0 errAlg1Digraph 3 = 1 := by
    rw [bfsDist_eq_macroDist]
    change (⨅ l ∈ (L0 : Set (Fin 4)), errAlg1Digraph.edist l 3).toNat = 1
    have he : errAlg1Digraph.edist 0 3 = 1 := by
      refine le_antisymm (Digraph.edist_le_of_adj (by simp [errAlg1Digraph])) ?_
      by_contra hlt; rw [not_le] at hlt
      have h0 : errAlg1Digraph.edist 0 3 = 0 := nonpos_iff_eq_zero.mp (Order.le_of_lt_add_one hlt)
      exact (by decide : (0 : Fin 4) ≠ 3) (Digraph.edist_eq_zero_iff.mp h0)
    simp [L0, he]
  have hreach : ∀ v : Fin 4, ∃ l ∈ L0, Relation.ReflTransGen errAlg1Digraph.Adj l v := by
    intro v; refine ⟨0, by simp [L0], ?_⟩; fin_cases v
    · exact .refl
    · exact Relation.ReflTransGen.single (by simp [errAlg1Digraph])
    · exact Relation.ReflTransGen.trans
        (.single (by simp [errAlg1Digraph] : errAlg1Digraph.Adj 0 1))
        (.single (by simp [errAlg1Digraph] : errAlg1Digraph.Adj 1 2))
    · exact Relation.ReflTransGen.single (by simp [errAlg1Digraph])
  refine ⟨hd3, ?_, wlStep4Shortcuts_raw_eq_empty_of_reachable L0 errAlg1Digraph hreach⟩
  rw [hd0, hd3]

/-- 3-node scalar-weighted network (`V = Fin 3`, `ι = Fin 1`, `dyn = 0`, sensor `{2}`) with arcs
`0 → 2`, `1 → 2`, and `2 → 0` for the Theorem 8 counterexample (`0729djhf.tex:310-313`). -/
def errThm8Net : MatrixWeightedNetwork (Fin 3) (Fin 1) where
  adj i j := if (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then 1 else 0
  adj_diag v := by fin_cases v <;> rfl
  dyn := 0
  leaders := {2}

/-- Dual partition `π = {{0, 1}, {2}}` (`Fin 3 → Fin 2`) on `errThm8Net`. -/
def errThm8Part : Fin 3 → Fin 2
  | 0 | 1 => 0
  | 2 => 1

/-- **Erratum 3 (`Theorem 8` counterexample)** (`0729djhf.tex:310-313`): `errThm8Part` is equitable
for `dualAdj errThm8Net`, yet `inDegree 0 ≠ inDegree 1`, no quotient matrix `L_π` intertwines
`Lᵀ` and `P_π`, and `observabilityRank = 3 > 2`. -/
theorem errThm8_counterexample :
    IsMatrixEquitable errThm8Part (dualAdj errThm8Net) ∧
      errThm8Net.inDegree 0 ≠ errThm8Net.inDegree 1 ∧
      (¬ ∃ L_π : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ,
        errThm8Net.systemMatrixᵀ * charMatrix errThm8Part (Fin 1) =
          charMatrix errThm8Part (Fin 1) * L_π) ∧
      Matrix.observabilityRank errThm8Net.systemMatrix
        (leaderInputMatrix ({2} : Finset (Fin 3)) (Fin 1) ℝ)ᵀ = 3 := by
  have heq : IsMatrixEquitable errThm8Part (dualAdj errThm8Net) := by
    intro r s hrs c; rw [sum_fin3_filter, sum_fin3_filter]
    fin_cases r <;> fin_cases s <;> simp [errThm8Part] at hrs <;>
      fin_cases c <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [errThm8Net, errThm8Part]
  have hdeg : errThm8Net.inDegree 0 ≠ errThm8Net.inDegree 1 := by
    intro h; have h00 := congrFun (congrFun h 0) 0
    rw [MatrixWeightedNetwork.inDegree_def, MatrixWeightedNetwork.inDegree_def,
      Fin.sum_univ_three, Fin.sum_univ_three] at h00
    simp [errThm8Net] at h00
  have hc2 : (Finset.univ.filter (fun x : Fin 3 ↦ x = 2)).card = 1 := by decide
  have hc01 : (Finset.univ.filter (fun x : Fin 3 ↦ x = 0 ∨ x = 1)).card = 2 := by decide
  have hmat2 : ((2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 2 := rfl
  have hnoquot : ¬ ∃ L_π : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ,
      errThm8Net.systemMatrixᵀ * charMatrix errThm8Part (Fin 1) =
        charMatrix errThm8Part (Fin 1) * L_π := by
    rintro ⟨L_π, hL⟩
    have h0 := congrFun (congrFun hL (0, 0)) (0, 0)
    have h1 := congrFun (congrFun hL (1, 0)) (0, 0)
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      MatrixWeightedNetwork.inDegree_def, errThm8Net, errThm8Part, hc2] at h0 h1
    linarith
  have hobs : Matrix.observabilityRank errThm8Net.systemMatrix
      (leaderInputMatrix ({2} : Finset (Fin 3)) (Fin 1) ℝ)ᵀ = 3 := by
    rw [observabilityRank_network_dual, Matrix.controllabilityRank_def,
      Matrix.controllabilitySubspace_eq_reachableSubmodule]
    let M := leaderInputMatrix ({2} : Finset (Fin 3)) (Fin 1) ℝ
    let u₀ : {v : Fin 3 // v ∈ ({2} : Finset (Fin 3))} × Fin 1 → ℝ := fun _ ↦ 1
    let v : Fin 3 → (Fin 3 × Fin 1 → ℝ) := fun k ↦
      (errThm8Net.systemMatrixᵀ ^ (k : ℕ) * M) *ᵥ u₀
    have hv_mem : Set.range v ⊆ Matrix.reachableSubmodule errThm8Net.systemMatrixᵀ M := by
      rintro _ ⟨k, rfl⟩; exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ k u₀
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 := congrFun hc (0, 0); have h1 := congrFun hc (1, 0); have h2 := congrFun hc (2, 0)
      simp only [Fin.sum_univ_three, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        v, Fin.val_zero, pow_zero, Matrix.one_mul, Fin.val_one, pow_one, Fin.val_two,
        pow_two, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique] at h0 h1 h2
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, M, u₀,
        MatrixWeightedNetwork.inDegree_def, errThm8Net, hc2, hc01, hmat2] at h0 h1 h2
      intro k; fin_cases k <;> simp <;> linarith
    have hle : Module.finrank ℝ (Matrix.reachableSubmodule errThm8Net.systemMatrixᵀ M) ≤ 3 :=
      (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_fintype_fun_eq_card])
    exact le_antisymm hle (finrank_ge_of_li v _ hv_mem hv_li)
  exact ⟨heq, hdeg, hnoquot, hobs⟩

end ErrataCounterexamples

end Papers.arxiv_2607_27852
