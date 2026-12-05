module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kubra Aksoy, Adnan Rashid, Osman Hasan,
   Sofiene Tahar, "On the Formalization of Network Topology Matrices in HOL", arXiv:2603.25682
   (v1), https://arxiv.org/abs/2603.25682v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25682.IncidenceRelations
public import Papers.arxiv_2603_25682.KronReduction
public import Papers.arxiv_2603_25682.ResistiveCircuits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Benchmark Witnesses and Hierarchy Non-Vacuity

Instantiates the benchmark network systems from Aksoy–Rashid–Hasan–Tahar (`arXiv:2603.25682v1`)
and verifies joint non-vacuity across all twelve structures of Figure `\label{fig:rellocal}`:

1. **IEEE 5-Bus Test System** (`Fig:weidgad` and `Fig: degrees`, `NTM.tex:345–468`): parametric
   five-bus, seven-edge `SimpleWdgSys ℕ` (`ieee5BusSys w hw`) and its unit-weight specialization
   (`ieee5BusBinarySys`), confirming exact matrix entries for `adjMat`, `dOut`, `dIn`, and `lapMat`
   as shown in `mat_adg.png`, `dout_mat.png`, `din_mat.png`, and `lapmatnew.png`, asymmetry,
   non-balance, `IsLaplacian`, and all four incidence factorizations.
2. **Non-symmetric weight-balanced directed cycle** (`weightedBalancedCycleSys`): demonstrates
   `G.dOut = G.dIn` and `(allOnes 3 ℝ)ᵀ * G.lapMat = 0` without adjacency symmetry.
3. **Symmetric binary triangle** (`symBinaryTriangleSys : SymBinaryWdgSys ℕ`): demonstrates all
   undirected unweighted properties (`adjMat.IsSymm`, `lapMat.IsSymm`, `weightMat = 1`,
   `IsLaplacian`, and positive resistive power dissipation via `toResistorNetwork`).
4. **Full twelve-level hierarchy non-vacuity** (`networkHierarchy_joint_witnesses`): proves joint
   existence of `≥ 3`-node non-degenerate witnesses across all twelve structures in Figure
   `\label{fig:rellocal}`.

## Main declarations

- `Papers.arxiv_2603_25682.ieee5BusSys`, `ieee5BusBinarySys`, `ieee5Idx`,
  `ieee5BusSys_adjMat_entries`, `ieee5BusSys_dOut_entries`, `ieee5BusSys_dIn_entries`,
  `ieee5BusSys_lapMat_entries`, `ieee5BusSys_properties`, `ieee5BusBinarySys_relations`.
- `Papers.arxiv_2603_25682.weightedBalancedCycleSys`, `weightedBalancedCycleSys_props`.
- `Papers.arxiv_2603_25682.symBinaryTriangleSys`, `symBinaryTriangleSys_props`.
- `Papers.arxiv_2603_25682.networkHierarchy_joint_witnesses`.

## Source correspondence

- `NTM.tex:220–320`, Figure `\label{fig:rellocal}` (`loc_hierch.png`): all twelve locales.
- `NTM.tex:345–468`, Figures `\label{Fig:weidgad}` and `\label{Fig: degrees}`: IEEE 5-bus
  system, adjacency matrix, out-degree matrix, in-degree matrix, and Laplacian matrix.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_25682

open scoped Matrix

/-! ### 1. IEEE 5-Bus System (`Fig:weidgad` and `Fig: degrees`) -/

section IEEE5Bus

private def ieee5Weight (w : Fin 7 → ℝ) (e : ℕ × ℕ) : ℝ :=
  if e = (1, 2) then w 0
  else if e = (1, 3) then w 1
  else if e = (2, 3) then w 2
  else if e = (2, 4) then w 3
  else if e = (2, 5) then w 4
  else if e = (3, 4) then w 5
  else if e = (4, 5) then w 6
  else 0

/-- Parametric IEEE 5-bus directed network system from Figure `\label{Fig:weidgad}` (`nodes =
[1, 2, 3, 4, 5]`, seven directed lines with positive real weights `w 0, ..., w 6`). -/
def ieee5BusSys (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k) : SimpleWdgSys ℕ where
  nodes := [1, 2, 3, 4, 5]
  edges := [(1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]
  network_wf := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  distincts := by decide
  edges_nempty := by decide
  no_multi_edg := by decide
  wei := ieee5Weight w
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [ieee5Weight] using hw _
  zero := by
    intro x y
    constructor
    · intro hmem
      simp only [ieee5Weight]
      split_ifs with h0 h1 h2 h3 h4 h5 h6
      · exact False.elim (hmem (by simp [h0]))
      · exact False.elim (hmem (by simp [h1]))
      · exact False.elim (hmem (by simp [h2]))
      · exact False.elim (hmem (by simp [h3]))
      · exact False.elim (hmem (by simp [h4]))
      · exact False.elim (hmem (by simp [h5]))
      · exact False.elim (hmem (by simp [h6]))
      · rfl
    · intro h0 hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h
      · have hpos : 0 < w 0 := hw 0; rw [h] at h0; simp [ieee5Weight] at h0; linarith
      · have hpos : 0 < w 1 := hw 1; rw [h] at h0; simp [ieee5Weight] at h0; linarith
      · have hpos : 0 < w 2 := hw 2; rw [h] at h0; simp [ieee5Weight] at h0; linarith
      · have hpos : 0 < w 3 := hw 3; rw [h] at h0; simp [ieee5Weight] at h0; linarith
      · have hpos : 0 < w 4 := hw 4; rw [h] at h0; simp [ieee5Weight] at h0; linarith
      · have hpos : 0 < w 5 := hw 5; rw [h] at h0; simp [ieee5Weight] at h0; linarith
      · have hpos : 0 < w 6 := hw 6; rw [h] at h0; simp [ieee5Weight] at h0; linarith
  no_self_loop := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Unit-weight IEEE 5-bus directed network (`w = 1`) as a `SimpleBinaryWdgSys ℕ`. -/
def ieee5BusBinarySys : SimpleBinaryWdgSys ℕ :=
  { toSimpleWdgSys := ieee5BusSys (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    wei_1 := by
      intro e he
      simp only [ieee5BusSys, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ieee5BusSys, ieee5Weight] }

/-- Canonical node index `0, ..., 4` for the IEEE 5-bus benchmark `ieee5BusSys`. -/
def ieee5Idx (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k) (k : Fin 5) :
    Fin (ieee5BusSys w hw).nodes.length :=
  ⟨k.1, by simp [ieee5BusSys]⟩

theorem ieee5Idx_def (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k) (k : Fin 5) :
    ieee5Idx w hw k = ⟨k.1, by simp [ieee5BusSys]⟩ := (rfl)

@[simp]
theorem ieee5Idx_val (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k) (k : Fin 5) :
    (ieee5Idx w hw k : ℕ) = k := (rfl)

/-- `ieee5Idx` is injective on `Fin 5`. -/
theorem ieee5Idx_injective (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k) :
    Function.Injective (ieee5Idx w hw) := fun _ _ h ↦
  Fin.ext (congrArg Fin.val h)

private lemma ieee5_sum_eq (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k)
    (f : Fin (ieee5BusSys w hw).nodes.length → ℝ) :
    (∑ j : Fin (ieee5BusSys w hw).nodes.length, f j) =
      f (ieee5Idx w hw 0) + f (ieee5Idx w hw 1) + f (ieee5Idx w hw 2) +
        f (ieee5Idx w hw 3) + f (ieee5Idx w hw 4) := by
  have hlen : (5 : ℕ) = (ieee5BusSys w hw).nodes.length := rfl
  let e : Fin 5 ≃ Fin (ieee5BusSys w hw).nodes.length := finCongr hlen
  rw [← Equiv.sum_comp e, Fin.sum_univ_five]
  rfl

/-- Exact adjacency matrix entries for the IEEE 5-bus graph (`mat_adg.png`). -/
theorem ieee5BusSys_adjMat_entries (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k) :
    let G := ieee5BusSys w hw
    let i := ieee5Idx w hw
    G.adjMat (i 0) (i 1) = w 0 ∧ G.adjMat (i 0) (i 2) = w 1 ∧
      G.adjMat (i 1) (i 2) = w 2 ∧ G.adjMat (i 1) (i 3) = w 3 ∧
      G.adjMat (i 1) (i 4) = w 4 ∧ G.adjMat (i 2) (i 3) = w 5 ∧
      G.adjMat (i 3) (i 4) = w 6 ∧ G.adjMat (i 1) (i 0) = 0 ∧
      G.adjMat (i 4) (i 0) = 0 := by
  dsimp only
  simp [ieee5BusSys, ieee5Weight, ieee5Idx]

/-- Exact diagonal out-degree entries for the IEEE 5-bus graph (`dout_mat.png`). -/
theorem ieee5BusSys_dOut_entries (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k) :
    let G := ieee5BusSys w hw
    let i := ieee5Idx w hw
    G.dOut (i 0) (i 0) = w 0 + w 1 ∧
      G.dOut (i 1) (i 1) = w 2 + w 3 + w 4 ∧
      G.dOut (i 2) (i 2) = w 5 ∧
      G.dOut (i 3) (i 3) = w 6 ∧
      G.dOut (i 4) (i 4) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [WdgSys.out_deg_mat_wei_out _ rfl, WdgSys.wei_out_adj, ieee5_sum_eq]
    simp [ieee5BusSys, ieee5Weight, ieee5Idx]

/-- Exact diagonal in-degree entries for the IEEE 5-bus graph (`din_mat.png`). -/
theorem ieee5BusSys_dIn_entries (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k) :
    let G := ieee5BusSys w hw
    let i := ieee5Idx w hw
    G.dIn (i 0) (i 0) = 0 ∧
      G.dIn (i 1) (i 1) = w 0 ∧
      G.dIn (i 2) (i 2) = w 1 + w 2 ∧
      G.dIn (i 3) (i 3) = w 3 + w 5 ∧
      G.dIn (i 4) (i 4) = w 4 + w 6 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [WdgSys.in_deg_mat_wei_in _ rfl, WdgSys.wei_in_adj, ieee5_sum_eq]
    simp [Matrix.transpose_apply, ieee5BusSys, ieee5Weight, ieee5Idx]

/-- Representative diagonal and off-diagonal Laplacian entries for the IEEE 5-bus graph
(`lapmatnew.png`). -/
theorem ieee5BusSys_lapMat_entries (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k) :
    let G := ieee5BusSys w hw
    let i := ieee5Idx w hw
    G.lapMat (i 0) (i 0) = w 0 + w 1 ∧
      G.lapMat (i 0) (i 1) = -w 0 ∧
      G.lapMat (i 0) (i 2) = -w 1 ∧
      G.lapMat (i 1) (i 1) = w 2 + w 3 + w 4 ∧
      G.lapMat (i 1) (i 2) = -w 2 ∧
      G.lapMat (i 2) (i 3) = -w 5 ∧
      G.lapMat (i 3) (i 4) = -w 6 ∧
      G.lapMat (i 4) (i 4) = 0 := by
  dsimp only
  have hd := ieee5BusSys_dOut_entries w hw
  have ha := ieee5BusSys_adjMat_entries w hw
  dsimp only at hd ha
  have hne : ∀ {a b : Fin 5}, a ≠ b → ieee5Idx w hw a ≠ ieee5Idx w hw b := fun hab h ↦
    hab ((ieee5Idx_injective w hw) h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [WdgSys.L_mat, Matrix.sub_apply, hd.1]
    simp [ieee5BusSys, ieee5Weight, ieee5Idx]
  · rw [((ieee5BusSys w hw).laplacian_index _ _).1 (hne (by decide)), ha.1]
  · rw [((ieee5BusSys w hw).laplacian_index _ _).1 (hne (by decide)), ha.2.1]
  · rw [WdgSys.L_mat, Matrix.sub_apply, hd.2.1]
    simp [ieee5BusSys, ieee5Weight, ieee5Idx]
  · rw [((ieee5BusSys w hw).laplacian_index _ _).1 (hne (by decide)), ha.2.2.1]
  · rw [((ieee5BusSys w hw).laplacian_index _ _).1 (hne (by decide)), ha.2.2.2.2.2.1]
  · rw [((ieee5BusSys w hw).laplacian_index _ _).1 (hne (by decide)), ha.2.2.2.2.2.2.1]
  · rw [WdgSys.L_mat, Matrix.sub_apply, hd.2.2.2.2]
    simp [ieee5BusSys, ieee5Weight, ieee5Idx]

/-- As stated in `NTM.tex:448`, the IEEE 5-bus system is neither symmetric nor weight-balanced,
while its Laplacian satisfies `IsLaplacian` and all four incidence factorizations hold. -/
theorem ieee5BusSys_properties (w : Fin 7 → ℝ) (hw : ∀ k, 0 < w k) :
    let G := ieee5BusSys w hw
    ¬ G.adjMat.IsSymm ∧
      G.dOut ≠ G.dIn ∧
      IsLaplacian G.lapMat ∧
      G.dOut = (G.outIncMat (R := ℝ)) * G.weightMat * (G.outIncMat (R := ℝ))ᵀ ∧
      G.dIn = (G.inIncMat (R := ℝ)) * G.weightMat * (G.inIncMat (R := ℝ))ᵀ ∧
      G.adjMat = (G.outIncMat (R := ℝ)) * G.weightMat * (G.inIncMat (R := ℝ))ᵀ ∧
      G.lapMat = (G.outIncMat (R := ℝ)) * G.weightMat * (G.incMat (R := ℝ))ᵀ := by
  dsimp only
  have ha := ieee5BusSys_adjMat_entries w hw
  have hdOut := ieee5BusSys_dOut_entries w hw
  have hdIn := ieee5BusSys_dIn_entries w hw
  dsimp only at ha hdOut hdIn
  refine ⟨?_, ?_, (ieee5BusSys w hw).L_laplacian,
    (ieee5BusSys w hw).rel_D_out_I_out_weightMat,
    (ieee5BusSys w hw).rel_D_in_I_in_weightMat,
    (ieee5BusSys w hw).rel_adj_Iout_Iin_weightMat,
    (ieee5BusSys w hw).rel_lap_inc_weightMat⟩
  · intro hsym
    have h01 := congrFun₂ hsym (ieee5Idx w hw 0) (ieee5Idx w hw 1)
    rw [Matrix.transpose_apply, ha.2.2.2.2.2.2.2.1, ha.1] at h01
    linarith [hw 0]
  · intro heq
    have h00 := congrFun₂ heq (ieee5Idx w hw 0) (ieee5Idx w hw 0)
    rw [hdOut.1, hdIn.1] at h00
    linarith [hw 0, hw 1]

/-- The unit-weight IEEE 5-bus network satisfies the binary digraph adjacency identity and
identity-weight incidence factorizations. -/
theorem ieee5BusBinarySys_relations :
    ieee5BusBinarySys.weightMat = 1 ∧
      ieee5BusBinarySys.adjMat = ieee5BusBinarySys.toFinDigraph.adjMatrix ℝ ∧
      ieee5BusBinarySys.lapMat =
        (ieee5BusBinarySys.outIncMat (R := ℝ)) * (ieee5BusBinarySys.incMat (R := ℝ))ᵀ :=
  ⟨ieee5BusBinarySys.weightMat_eq_one,
    ieee5BusBinarySys.toBinaryWdgSys.adjMat_eq_toFinDigraph_adjMatrix,
    ieee5BusBinarySys.rel_lap_inc⟩

end IEEE5Bus

/-! ### 2. Non-Symmetric Weight-Balanced Cycle and Symmetric Binary Triangle -/

section CycleAndTriangle

/-- Directed 3-cycle `[0, 1, 2]` with uniform edge weight `2`: weight-balanced without symmetry. -/
def weightedBalancedCycleSys : WdgSys ℕ where
  nodes := [0, 1, 2]
  edges := [(0, 1), (1, 2), (2, 0)]
  network_wf := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  distincts := by decide
  edges_nempty := by decide
  no_multi_edg := by decide
  wei e := if e = (0, 1) ∨ e = (1, 2) ∨ e = (2, 0) then 2 else 0
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> norm_num
  zero := by
    intro x y
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    split_ifs with h <;> simp_all

private lemma cycle_sum_eq (f : Fin weightedBalancedCycleSys.nodes.length → ℝ) :
    (∑ j : Fin weightedBalancedCycleSys.nodes.length, f j) =
      f ⟨0, by simp [weightedBalancedCycleSys]⟩ +
        f ⟨1, by simp [weightedBalancedCycleSys]⟩ +
        f ⟨2, by simp [weightedBalancedCycleSys]⟩ := by
  have hlen : (3 : ℕ) = weightedBalancedCycleSys.nodes.length := rfl
  let e : Fin 3 ≃ Fin weightedBalancedCycleSys.nodes.length := finCongr hlen
  rw [← Equiv.sum_comp e, Fin.sum_univ_three]
  rfl

/-- `weightedBalancedCycleSys` is weight-balanced with vanishing column sums (`zero_col_sums`) and
satisfies `IsLaplacian`, yet its adjacency matrix is not symmetric. -/
theorem weightedBalancedCycleSys_props :
    weightedBalancedCycleSys.dOut = weightedBalancedCycleSys.dIn ∧
      (allOnes weightedBalancedCycleSys.nodes.length ℝ)ᵀ * weightedBalancedCycleSys.lapMat = 0 ∧
      ¬ weightedBalancedCycleSys.adjMat.IsSymm ∧
      IsLaplacian weightedBalancedCycleSys.lapMat := by
  have hbal : ∀ i : Fin weightedBalancedCycleSys.nodes.length,
      weightBalanced weightedBalancedCycleSys.nodes weightedBalancedCycleSys.edges
        weightedBalancedCycleSys.wei (weightedBalancedCycleSys.nodes[i]) := by
    intro ⟨k, hk⟩
    have hk3 : k < 3 := hk
    rw [weightBalanced_iff, weiOutdegree_def, weiIndegree_def, cycle_sum_eq, cycle_sum_eq]
    interval_cases k <;> simp [weightedBalancedCycleSys]
  have hd : weightedBalancedCycleSys.dOut = weightedBalancedCycleSys.dIn :=
    weightedBalancedCycleSys.wei_balanced_in_out_deg hbal
  have hcol : (allOnes weightedBalancedCycleSys.nodes.length ℝ)ᵀ *
      weightedBalancedCycleSys.lapMat = 0 :=
    weightedBalancedCycleSys.zero_col_sums.mp hd.symm
  have hnsym : ¬ weightedBalancedCycleSys.adjMat.IsSymm := by
    intro hsym
    have h01 := congrFun₂ hsym ⟨0, weightedBalancedCycleSys.zero_lt_nodes_length⟩
      ⟨1, by simp [weightedBalancedCycleSys]⟩
    simp [Matrix.transpose_apply, weightedBalancedCycleSys] at h01
  exact ⟨hd, hcol, hnsym, weightedBalancedCycleSys.L_laplacian⟩

/-- Symmetric, loopless, unit-weight complete triangle `K₃` inhabiting `SymBinaryWdgSys ℕ`. -/
def symBinaryTriangleSys : SymBinaryWdgSys ℕ where
  nodes := [0, 1, 2]
  edges := [(0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2)]
  network_wf := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  distincts := by decide
  edges_nempty := by decide
  no_multi_edg := by decide
  wei e :=
    if e = (0, 1) ∨ e = (1, 0) ∨ e = (1, 2) ∨ e = (2, 1) ∨ e = (2, 0) ∨ e = (0, 2)
    then 1 else 0
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  zero := by
    intro x y
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    split_ifs with h <;> simp_all
  symmetric := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  sym_weight := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  wei_1 := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma triangle_sum_eq (f : Fin symBinaryTriangleSys.nodes.length → ℝ) :
    (∑ j : Fin symBinaryTriangleSys.nodes.length, f j) =
      f ⟨0, by simp [symBinaryTriangleSys]⟩ +
        f ⟨1, by simp [symBinaryTriangleSys]⟩ +
        f ⟨2, by simp [symBinaryTriangleSys]⟩ := by
  have hlen : (3 : ℕ) = symBinaryTriangleSys.nodes.length := rfl
  let e : Fin 3 ≃ Fin symBinaryTriangleSys.nodes.length := finCongr hlen
  rw [← Equiv.sum_comp e, Fin.sum_univ_three]
  rfl

/-- Structural, spectral, and resistive-power verification on `symBinaryTriangleSys`. -/
theorem symBinaryTriangleSys_props :
    let v : Fin symBinaryTriangleSys.nodes.length → ℝ :=
      fun i ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 0 else -1
    symBinaryTriangleSys.adjMat.IsSymm ∧
      symBinaryTriangleSys.lapMat.IsSymm ∧
      symBinaryTriangleSys.toBinaryWdgSys.weightMat = 1 ∧
      IsLaplacian symBinaryTriangleSys.lapMat ∧
      symBinaryTriangleSys.toResistorNetwork.laplacianMatrix = symBinaryTriangleSys.lapMat ∧
      dotProduct v (symBinaryTriangleSys.lapMat *ᵥ v) = 6 ∧
      (1 / 2 : ℝ) * ∑ i : Fin symBinaryTriangleSys.nodes.length,
        ∑ j : Fin symBinaryTriangleSys.nodes.length,
          symBinaryTriangleSys.powerDissipated v i j = 6 := by
  dsimp only
  let v : Fin symBinaryTriangleSys.nodes.length → ℝ :=
    fun i ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 0 else -1
  have hquad : dotProduct v (symBinaryTriangleSys.lapMat *ᵥ v) = 6 := by
    rw [symBinaryTriangleSys.useful_eq2, triangle_sum_eq]
    simp_rw [triangle_sum_eq]
    simp [symBinaryTriangleSys, v]
    norm_num
  have hpow : (1 / 2 : ℝ) * ∑ i : Fin symBinaryTriangleSys.nodes.length,
      ∑ j : Fin symBinaryTriangleSys.nodes.length,
        symBinaryTriangleSys.powerDissipated v i j = 6 := by
    rw [symBinaryTriangleSys.total_pow_dissp v, hquad]
  exact ⟨symBinaryTriangleSys.adjmat_sym,
    symBinaryTriangleSys.laplacian_mat_sym,
    symBinaryTriangleSys.toBinaryWdgSys.weightMat_eq_one,
    symBinaryTriangleSys.L_laplacian,
    symBinaryTriangleSys.toResistorNetwork_laplacianMatrix,
    hquad, hpow⟩

end CycleAndTriangle

/-! ### 3. Joint Twelve-Level Hierarchy Non-Vacuity (`Fig:rellocal`) -/

section JointHierarchy

/-- Joint non-vacuity witness inhabiting every structure in the twelve-level network-system
hierarchy (`Fig:rellocal`, `NTM.tex:220–320`) on concrete `≥ 3`-node graphs. -/
theorem networkHierarchy_joint_witnesses :
    ∃ (G₁ : NetwSys ℕ) (G₂ : NonemptyNetwSys ℕ) (G₃ : NomultiNetwSys ℕ)
      (G₄ : SymNetwSys ℕ) (G₅ : SimpleNetwSys ℕ) (G₆ : WdgSys ℕ)
      (G₇ : SimpleWdgSys ℕ) (G₈ : BinaryWdgSys ℕ) (G₉ : PartitionedWdgSys ℕ)
      (G₁₀ : SymWdgSys ℕ) (G₁₁ : SimpleBinaryWdgSys ℕ) (G₁₂ : SymBinaryWdgSys ℕ),
      3 ≤ G₁.nodes.length ∧ 3 ≤ G₂.nodes.length ∧ 3 ≤ G₃.nodes.length ∧
      3 ≤ G₄.nodes.length ∧ 3 ≤ G₅.nodes.length ∧ 3 ≤ G₆.nodes.length ∧
      3 ≤ G₇.nodes.length ∧ 3 ≤ G₈.nodes.length ∧ 3 ≤ G₉.nodes.length ∧
      3 ≤ G₁₀.nodes.length ∧ 3 ≤ G₁₁.nodes.length ∧ 3 ≤ G₁₂.nodes.length := by
  refine ⟨symBinaryTriangleSys.toNetwSys,
    symBinaryTriangleSys.toNonemptyNetwSys,
    symBinaryTriangleSys.toNomultiNetwSys,
    symBinaryTriangleSys.toSymNetwSys,
    ieee5BusBinarySys.toSimpleNetwSys,
    weightedBalancedCycleSys,
    ieee5BusBinarySys.toSimpleWdgSys,
    ieee5BusBinarySys.toBinaryWdgSys,
    fourNodeKronSys,
    threeNodeResistorSys,
    ieee5BusBinarySys,
    symBinaryTriangleSys, ?_⟩
  simp only [SimpleWdgSys.toSimpleNetwSys_toNomultiNetwSys,
    SymWdgSys.toSymNetwSys_toNonemptyNetwSys, SimpleBinaryWdgSys.toBinaryWdgSys_toWdgSys,
    fourNodeKronSys_nodes_length]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (symWdgSys_witness).1, ?_, ?_⟩
  all_goals simp [symBinaryTriangleSys, ieee5BusBinarySys, ieee5BusSys, weightedBalancedCycleSys]

end JointHierarchy

end Papers.arxiv_2603_25682
