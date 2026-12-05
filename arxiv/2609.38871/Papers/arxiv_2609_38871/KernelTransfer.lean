module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See Papers/arxiv_2609_38871/README.md. -/

public import Papers.arxiv_2609_38871.CartesianMesh
public import Papers.arxiv_2609_38871.DiscreteComplex3D
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Kernel-Preserving Coarse-to-Fine Transfer and Tree-Cotree Gauge
Equivalence between `Z_h` and the 2D/3D incidence complexes, nested nodal/edge prolongations,
tree-cotree gauge, transfers `P_Z`, full rank, and basis curl locality (`arXiv:2609.38871`,
`nearly-2g-arxiv.tex`, standard Lean axioms).

## Source correspondence
- Section 3.1: `prolongPotential2D`,
  `kernelTransfer2D`, `kernelTransferMat2D`, `prolongPotential3D`, `prolongEdge3D`,
  `sumCoarseEdge3D`, `prolongEdge3D_edge_sum`, `prolongEdge3D_comp_grad3D`, `CotreeEdge3D`,
  `gaugeInject3D`, `kernelTransfer3D`, `kernelTransferMat3D`,
  `range_kernelTransfer2D_le_volumetricKernel`, `range_kernelTransfer3D_le_volumetricKernel`.
- Section 4.2: `finrank_volumetricKernel_two`, `finrank_volumetricKernel_three`,
  `finrank_volumetricKernel_three_of_two_le`, `range_curlDisp2D_eq_volumetricKernel`,
  `range_curlDisp3D_eq_volumetricKernel`, `kernelTransfer2D_injective`,
  `kernelTransfer3D_injective`, `finrank_range_kernelTransfer2D`,
  `finrank_range_kernelTransfer3D`, `finrank_range_kernelTransfer3D_of_two_le`,
  `range_curlDisp3D_comp_gaugeInject3D_eq_volumetricKernel`.
- Section 4.3: `CotreeDof3D`, `cotreeEdge3DEquiv`,
  `cotreeBasis`, `curlDisp2D_basis_support`, `curlDisp3D_cotreeBasis_support`.

## Formalization Notes
None. -/

public section
namespace Papers.arxiv_2609_38871
open Matrix Module

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma matM_eq_ite (n : ℕ) (a : Fin (n + 1)) (i : Fin n) :
    matM n a i = if i.val = a.val ∨ i.val + 1 = a.val then 1 else 0 := by
  rw [matM_apply]; simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | norm_num
private lemma matG_eq_ite (n : ℕ) (a : Fin (n + 1)) (i : Fin n) :
    matG n a i = if i.val + 1 = a.val then 1 else if i.val = a.val then -1 else 0 := by
  rw [matG_apply]; simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | norm_num
private lemma factored_dim_eq_poly {m : ℕ} (hm : 2 ≤ m) :
    (m - 1) ^ 2 * (2 * m + 1) = 2 * m ^ 3 - 3 * m ^ 2 + 1 := by
  rcases m with _ | k; · omega
  simp only [Nat.add_sub_cancel]; have : 3 * (k + 1) ^ 2 ≤ 2 * (k + 1) ^ 3 := by nlinarith
  have : 2 * (k + 1) ^ 3 + 1 = 3 * (k + 1) ^ 2 + k ^ 2 * (2 * (k + 1) + 1) := by ring
  omega
private lemma matMG_term {n : ℕ} (a : Fin (n + 1)) (i : Fin n) :
    (if i.val = a.val ∨ i.val + 1 = a.val then (1 : ℝ) else 0) = matM n a i ∧
    (if i.val = a.val ∨ i.val + 1 = a.val then
      (if i.val + 1 = a.val then (1 : ℝ) else -1) else 0) = matG n a i := by
  rw [matM_eq_ite, matG_eq_ite]; by_cases h1 : i.val = a.val <;>
    by_cases h2 : i.val + 1 = a.val <;> simp [h1, h2]
private abbrev mk1DLin {α β : Type*} (f : (α → ℝ) → β → ℝ)
    (h1 : ∀ g₁ g₂ s, f (g₁ + g₂) s = f g₁ s + f g₂ s)
    (h2 : ∀ (c : ℝ) g s, f (c • g) s = c * f g s) : (α → ℝ) →ₗ[ℝ] (β → ℝ) :=
  ⟨⟨f, fun g₁ g₂ ↦ funext (h1 g₁ g₂)⟩, fun c g ↦ funext (h2 c g)⟩
private abbrev mkLinEquiv {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (toF : A → B) (invF : B → A) (hl : Function.LeftInverse invF toF)
    (hr : Function.RightInverse invF toF) (ha : ∀ x y, toF (x + y) = toF x + toF y)
    (hs : ∀ (c : ℝ) x, toF (c • x) = c • toF x) : A ≃ₗ[ℝ] B :=
  { Equiv.mk toF invF hl hr with map_add' := ha, map_smul' := hs }

/-! ### 1. Equivalence Bridge Between `CartesianMesh` and `divHat2D` / `divHat3D` -/
/-- Linear equivalence identifying `DispSpace 2 n` with pair-indexed cell arrays. -/
def disp2DToPair (n : ℕ) : DispSpace 2 n ≃ₗ[ℝ] ((Fin n × Fin n) × Fin 2 → ℝ) :=
  mkLinEquiv (fun v q ↦ v ![q.1.1, q.1.2] q.2) (fun w c d ↦ w ((c 0, c 1), d))
    (fun v ↦ by ext c d; exact congrArg (v · d) (by ext j; fin_cases j <;> rfl))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Linear equivalence identifying `VertexScalar 2 n` with pair-indexed vertex arrays. -/
def vertex2DToPair (n : ℕ) : VertexScalar 2 n ≃ₗ[ℝ] (Fin (n + 1) × Fin (n + 1) → ℝ) :=
  mkLinEquiv (fun f p ↦ f ![p.1, p.2]) (fun g a ↦ g (a 0, a 1))
    (fun f ↦ funext fun a ↦ congrArg f (by ext j; fin_cases j <;> rfl))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Exact agreement of `unweightedDiv` on `DispSpace 2 n` with `divHat2D`. -/
theorem vertex2DToPair_unweightedDiv (n : ℕ) (v : DispSpace 2 n) :
    vertex2DToPair n (unweightedDiv v) = divHat2D n (disp2DToPair n v) := by
  ext ⟨a, b⟩; change unweightedDiv v ![a, b] = _
  rw [unweightedDiv_def, incidentCells_def, Finset.sum_filter, divHat2D_apply]
  have hcell (c : Cell 2 n) :
      (if Incident ![a, b] c then ∑ j : Fin 2, sideSign ![a, b] c j * v c j else 0) =
      matG n a (c 0) * matM n b (c 1) * disp2DToPair n v ((c 0, c 1), 0) +
      matM n a (c 0) * matG n b (c 1) * disp2DToPair n v ((c 0, c 1), 1) := by
    change _ = _ * (v ![c 0, c 1] 0) + _ * (v ![c 0, c 1] 1)
    have h0 : (![a, b] : Vertex 2 n) 0 = a := rfl; have h1 : (![a, b] : Vertex 2 n) 1 = b := rfl
    simp only [incident_iff, Fin.forall_fin_two, h0, h1]
    rw [show ![c 0, c 1] = c by ext j; fin_cases j <;> rfl, Fin.sum_univ_two, sideSign_def,
      sideSign_def, h0, h1, ← (matMG_term a (c 0)).1, ← (matMG_term a (c 0)).2,
      ← (matMG_term b (c 1)).1, ← (matMG_term b (c 1)).2]
    by_cases p0 : (c 0).val = a.val <;> by_cases q0 : (c 0).val + 1 = a.val <;>
      by_cases p1 : (c 1).val = b.val <;> by_cases q1 : (c 1).val + 1 = b.val <;>
      simp [p0, q0, p1, q1]
  simp_rw [hcell]; rw [← Equiv.sum_comp ⟨fun p : Fin n × Fin n ↦ ![p.1, p.2], fun c ↦
    (c 0, c 1), fun ⟨_, _⟩ ↦ rfl, fun c ↦ by ext j; fin_cases j <;> rfl⟩, Fintype.sum_prod_type]
  rfl
/-- The 2D cell-centered discrete curl `K_h` valued in `DispSpace 2 n`. -/
noncomputable def curlDisp2D (n : ℕ) (h : ℝ) : Potential2D n →ₗ[ℝ] DispSpace 2 n :=
  (disp2DToPair n).symm.toLinearMap.comp (curl2D n h)
/-- Injectivity of `curlDisp2D n h` for `h ≠ 0`. -/
theorem curlDisp2D_injective (n : ℕ) {h : ℝ} (hh : h ≠ 0) : Function.Injective (curlDisp2D n h) :=
  (disp2DToPair n).symm.injective.comp (curl2D_injective n hh)
private lemma ker_volumetric_comap {d n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {α ι : Type*} [AddCommGroup α] [Module ℝ α] (eD : DispSpace d n ≃ₗ[ℝ] α)
    (eV : VertexScalar d n ≃ₗ[ℝ] (ι → ℝ)) (divOp : α →ₗ[ℝ] (ι → ℝ))
    (hdiv : ∀ v, eV (unweightedDiv v) = divOp (eD v)) :
    volumetricKernel (d := d) (n := n) h = (LinearMap.ker divOp).comap eD.toLinearMap := by
  change LinearMap.ker (discreteDivLin (d := d) (n := n) h) = _
  rw [ker_discreteDivLin_eq_ker_unweightedDivLin (by omega) hh]; ext v
  simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_coe]
  exact ⟨fun hv ↦ by rw [← hdiv, show unweightedDiv v = 0 from funext fun a ↦
      (unweightedDivLin_apply v a).symm.trans (congrFun hv a), map_zero],
    fun hv ↦ by have h0 : unweightedDiv v = 0 := eV.injective (by rw [hdiv, hv, map_zero])
                ext a; rw [unweightedDivLin_apply, Pi.zero_apply, h0]; rfl⟩
private lemma discreteDiv_comp_curl_of_equiv {d n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {α β ι : Type*} [AddCommGroup α] [Module ℝ α] [AddCommGroup β] [Module ℝ β]
    (eD : DispSpace d n ≃ₗ[ℝ] α) (eV : VertexScalar d n ≃ₗ[ℝ] (ι → ℝ))
    (divOp : α →ₗ[ℝ] (ι → ℝ)) (curlOp : β →ₗ[ℝ] α)
    (hdiv : ∀ v, eV (unweightedDiv v) = divOp (eD v)) (horth : divOp.comp curlOp = 0) :
    (discreteDivLin (d := d) (n := n) h).comp (eD.symm.toLinearMap.comp curlOp) = 0 := by
  refine LinearMap.ext fun ψ ↦ ?_; rw [LinearMap.comp_apply, LinearMap.zero_apply,
    ← LinearMap.mem_ker]; change _ ∈ volumetricKernel (d := d) (n := n) h
  rw [ker_volumetric_comap hn hh eD eV divOp hdiv, Submodule.mem_comap, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.mem_ker, ← LinearMap.comp_apply, horth]; rfl
private lemma finrank_volumetricKernel_of_equiv {d n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {α ι : Type*} [AddCommGroup α] [Module ℝ α] (eD : DispSpace d n ≃ₗ[ℝ] α)
    (eV : VertexScalar d n ≃ₗ[ℝ] (ι → ℝ)) (divOp : α →ₗ[ℝ] (ι → ℝ))
    (hdiv : ∀ v, eV (unweightedDiv v) = divOp (eD v)) :
    finrank ℝ (volumetricKernel (d := d) (n := n) h) = finrank ℝ (LinearMap.ker divOp) := by
  rw [ker_volumetric_comap hn hh eD eV divOp hdiv, ← LinearEquiv.finrank_map_eq eD,
    Submodule.map_comap_eq_of_surjective eD.surjective]
/-- Complex orthogonality `D_h K_h = 0` on `DispSpace 2 n` for `1 ≤ n` and `0 < h`. -/
theorem discreteDivLin_comp_curlDisp2D {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    (discreteDivLin (d := 2) (n := n) h).comp (curlDisp2D n h) = 0 :=
  discreteDiv_comp_curl_of_equiv hn hh (disp2DToPair n) (vertex2DToPair n) (divHat2D n)
    (curl2D n h) (vertex2DToPair_unweightedDiv n) (divHat2D_comp_curl2D n h)
/-- Exact dimension `(n - 1)^2` of the 2D volumetric kernel `Z_h` for `1 ≤ n` and `0 < h`. -/
theorem finrank_volumetricKernel_two {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    Module.finrank ℝ (volumetricKernel (d := 2) (n := n) h) = (n - 1) ^ 2 := by
  rw [finrank_volumetricKernel_of_equiv hn hh (disp2DToPair n) (vertex2DToPair n) (divHat2D n)
    (vertex2DToPair_unweightedDiv n), finrank_ker_divHat2D hn]
/-- Exactness `range(K_h) = Z_h` on `DispSpace 2 n` for `1 ≤ n` and `0 < h`. -/
theorem range_curlDisp2D_eq_volumetricKernel {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    LinearMap.range (curlDisp2D n h) = volumetricKernel (d := 2) (n := n) h := by
  refine Submodule.eq_of_le_of_finrank_eq (by
      rintro _ ⟨ψ, rfl⟩
      exact LinearMap.congr_fun (discreteDivLin_comp_curlDisp2D hn hh) ψ) ?_
  rw [LinearMap.finrank_range_of_inj (curlDisp2D_injective n hh.ne'),
    finrank_volumetricKernel_two hn hh, finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]
/-- Linear equivalence identifying `DispSpace 3 n` with triple-indexed cell arrays. -/
def disp3DToTriple (n : ℕ) : DispSpace 3 n ≃ₗ[ℝ] ((Fin n × Fin n × Fin n) × Fin 3 → ℝ) :=
  mkLinEquiv (fun v q ↦ v ![q.1.1, q.1.2.1, q.1.2.2] q.2) (fun w c d ↦ w ((c 0, c 1, c 2), d))
    (fun v ↦ by ext c d; exact congrArg (v · d) (by ext j; fin_cases j <;> rfl))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Linear equivalence identifying `VertexScalar 3 n` with triple-indexed vertex arrays. -/
def vertex3DToTriple (n : ℕ) :
    VertexScalar 3 n ≃ₗ[ℝ] (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → ℝ) :=
  mkLinEquiv (fun f p ↦ f ![p.1, p.2.1, p.2.2]) (fun g a ↦ g (a 0, a 1, a 2))
    (fun f ↦ funext fun a ↦ congrArg f (by ext j; fin_cases j <;> rfl))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Exact agreement of `unweightedDiv` on `DispSpace 3 n` with `divHat3D`. -/
theorem vertex3DToTriple_unweightedDiv (n : ℕ) (v : DispSpace 3 n) :
    vertex3DToTriple n (unweightedDiv v) = divHat3D n (disp3DToTriple n v) := by
  ext ⟨a, b, c⟩; change unweightedDiv v ![a, b, c] = _
  rw [unweightedDiv_def, incidentCells_def, Finset.sum_filter, divHat3D_apply]
  have hcell (q : Cell 3 n) :
      (if Incident ![a, b, c] q then ∑ j : Fin 3, sideSign ![a, b, c] q j * v q j else 0) =
      matG n a (q 0) * matM n b (q 1) * matM n c (q 2) * disp3DToTriple n v ((q 0, q 1, q 2), 0) +
      matM n a (q 0) * matG n b (q 1) * matM n c (q 2) * disp3DToTriple n v ((q 0, q 1, q 2), 1) +
      matM n a (q 0) * matM n b (q 1) * matG n c (q 2) *
        disp3DToTriple n v ((q 0, q 1, q 2), 2) := by
    change _ = _ * (v ![q 0, q 1, q 2] 0) + _ * (v ![q 0, q 1, q 2] 1) +
      _ * (v ![q 0, q 1, q 2] 2)
    have h0 : (![a, b, c] : Vertex 3 n) 0 = a := rfl
    have h1 : (![a, b, c] : Vertex 3 n) 1 = b := rfl
    have h2 : (![a, b, c] : Vertex 3 n) 2 = c := rfl
    simp only [incident_iff, forall_fin_three, h0, h1, h2]
    rw [show ![q 0, q 1, q 2] = q by ext j; fin_cases j <;> rfl, Fin.sum_univ_three,
      sideSign_def, sideSign_def, sideSign_def, h0, h1, h2, ← (matMG_term a (q 0)).1,
      ← (matMG_term a (q 0)).2, ← (matMG_term b (q 1)).1, ← (matMG_term b (q 1)).2,
      ← (matMG_term c (q 2)).1, ← (matMG_term c (q 2)).2]
    by_cases p0 : (q 0).val = a.val <;> by_cases q0 : (q 0).val + 1 = a.val <;>
      by_cases p1 : (q 1).val = b.val <;> by_cases q1 : (q 1).val + 1 = b.val <;>
      by_cases p2 : (q 2).val = c.val <;> by_cases q2 : (q 2).val + 1 = c.val <;>
      simp [p0, q0, p1, q1, p2, q2]
  simp_rw [hcell]; rw [← Equiv.sum_comp ⟨fun p : Fin n × Fin n × Fin n ↦ ![p.1, p.2.1, p.2.2],
    fun q ↦ (q 0, q 1, q 2), fun ⟨_, _, _⟩ ↦ rfl, fun q ↦ by ext j; fin_cases j <;> rfl⟩,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type]; rfl
/-- The 3D cell-centered discrete curl `K_h` valued in `DispSpace 3 n`. -/
noncomputable def curlDisp3D (n : ℕ) (h : ℝ) : Edge3D n →ₗ[ℝ] DispSpace 3 n :=
  (disp3DToTriple n).symm.toLinearMap.comp (curl3D n h)
/-- Complex orthogonality `D_h K_h = 0` on `DispSpace 3 n` for `1 ≤ n` and `0 < h`. -/
theorem discreteDivLin_comp_curlDisp3D {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    (discreteDivLin (d := 3) (n := n) h).comp (curlDisp3D n h) = 0 :=
  discreteDiv_comp_curl_of_equiv hn hh (disp3DToTriple n) (vertex3DToTriple n) (divHat3D n)
    (curl3D n h) (vertex3DToTriple_unweightedDiv n) (divHat3D_comp_curl3D n h)
/-- Factored dimension `(n - 1)^2 * (2 * n + 1)` of the 3D volumetric kernel `Z_h`. -/
theorem finrank_volumetricKernel_three {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    Module.finrank ℝ (volumetricKernel (d := 3) (n := n) h) = (n - 1) ^ 2 * (2 * n + 1) := by
  rw [finrank_volumetricKernel_of_equiv hn hh (disp3DToTriple n) (vertex3DToTriple n) (divHat3D n)
    (vertex3DToTriple_unweightedDiv n), finrank_ker_divHat3D_eq_factored hn]
/-- Polynomial dimension `2 * n^3 - 3 * n^2 + 1` of the 3D volumetric kernel `Z_h` for `2 ≤ n`. -/
theorem finrank_volumetricKernel_three_of_two_le {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h) :
    Module.finrank ℝ (volumetricKernel (d := 3) (n := n) h) = 2 * n ^ 3 - 3 * n ^ 2 + 1 := by
  rw [finrank_volumetricKernel_three (by omega) hh, factored_dim_eq_poly hn]
/-- Exactness `range(K_h) = Z_h` on `DispSpace 3 n` for `1 ≤ n` and `0 < h`. -/
theorem range_curlDisp3D_eq_volumetricKernel {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    LinearMap.range (curlDisp3D n h) = volumetricKernel (d := 3) (n := n) h := by
  refine Submodule.eq_of_le_of_finrank_eq (by
      rintro _ ⟨e, rfl⟩
      exact LinearMap.congr_fun (discreteDivLin_comp_curlDisp3D hn hh) e) ?_
  have hrk := LinearMap.finrank_range_add_finrank_ker (curlDisp3D n h)
  rw [show LinearMap.ker (curlDisp3D n h) = LinearMap.ker (curl3D n h) by ext; simp [curlDisp3D],
    ker_curl3D_eq_range_grad3D n hh.ne', LinearMap.finrank_range_of_inj (grad3D_injective n)] at hrk
  simp only [finrank_prod, finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrk
  rw [finrank_volumetricKernel_three hn hh]; rcases n with _ | k; · omega
  simp only [Nat.add_sub_cancel] at hrk ⊢
  have : (k + 1) * (k * k) + (k * ((k + 1) * k) + k * (k * (k + 1))) =
      k * (k * k) + k ^ 2 * (2 * (k + 1) + 1) := by ring
  omega

/-! ### 2. Clean 1D Factorized Transfers and 2D/3D Prolongation Operators -/
/-- One-dimensional piecewise-linear nodal interpolation from `m + 1` to `m * k + 1` nodes. -/
noncomputable def prolongNode1D (m k : ℕ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m * k + 1) → ℝ) :=
  mk1DLin (fun f s ↦ if hk : k = 0 then 0 else if hs : s.val = m * k then f (Fin.last m) else
    have : s.val / k < m := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hk)).mpr (by omega)
    (1 - ((s.val % k : ℕ) : ℝ) / k) * f ⟨s.val / k, by omega⟩ +
      (((s.val % k : ℕ) : ℝ) / k) * f ⟨s.val / k + 1, by omega⟩)
    (fun _ _ _ ↦ by dsimp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
/-- One-dimensional piecewise-constant edge distribution across `k` fine subedges. -/
noncomputable def prolongEdge1D (m k : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin (m * k) → ℝ) :=
  mk1DLin (fun g s ↦ if hk : k = 0 then 0 else (k : ℝ)⁻¹ *
      g ⟨s.val / k, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hk)).mpr s.isLt⟩)
    (fun _ _ _ ↦ by dsimp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
/-- One-dimensional coarse-edge restriction summing fine edge values over `k` subedges. -/
def sumEdge1D (m k : ℕ) : (Fin (m * k) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  mk1DLin (fun e I ↦ ∑ r : Fin k, e ⟨I.val * k + r.val, by
      have := I.isLt; have := r.isLt; nlinarith⟩)
    (fun _ _ _ ↦ by simp [Pi.add_apply, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum])
/-- Evaluation of `prolongNode1D m k f` at coarse node multiples `a * k`. -/
theorem prolongNode1D_mul (m k : ℕ) (hk : 1 ≤ k) (f : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    prolongNode1D m k f ⟨a.val * k, by have := a.isLt; nlinarith⟩ = f a := by
  have hk0 : k ≠ 0 := by omega
  dsimp only [prolongNode1D, mk1DLin, LinearMap.coe_mk, AddHom.coe_mk]; simp only [hk0, ↓reduceDIte]
  split_ifs; · exact congrArg f (Fin.ext (by nlinarith)).symm
  · simp [Nat.mul_div_left _ (Nat.pos_of_ne_zero hk0)]
/-- Preservation of the left endpoint value under `prolongNode1D`. -/
@[simp] theorem prolongNode1D_zero (m k : ℕ) (hk : 1 ≤ k) (f : Fin (m + 1) → ℝ) :
    prolongNode1D m k f 0 = f 0 := by simpa using prolongNode1D_mul m k hk f 0
/-- Preservation of the right endpoint value under `prolongNode1D`. -/
@[simp] theorem prolongNode1D_last (m k : ℕ) (hk : 1 ≤ k) (f : Fin (m + 1) → ℝ) :
    prolongNode1D m k f (Fin.last (m * k)) = f (Fin.last m) :=
  prolongNode1D_mul m k hk f (Fin.last m)
/-- Summing `prolongEdge1D m k g` over each block of `k` fine subedges recovers `g`. -/
theorem sumEdge1D_prolongEdge1D (m k : ℕ) (hk : 1 ≤ k) (g : Fin m → ℝ) :
    sumEdge1D m k (prolongEdge1D m k g) = g := by
  have hk0 : k ≠ 0 := by omega
  ext I; dsimp only [sumEdge1D, mk1DLin, LinearMap.coe_mk, AddHom.coe_mk]
  have hterm (r : Fin k) : prolongEdge1D m k g ⟨I.val * k + r.val,
      by have := I.isLt; have := r.isLt; nlinarith⟩ = (k : ℝ)⁻¹ * g I := by
    dsimp only [prolongEdge1D, mk1DLin, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [hk0, ↓reduceDIte]
    exact congrArg ((k : ℝ)⁻¹ * g ·) (Fin.ext (by
      dsimp only
      rw [Nat.add_comm (I.val * k) r.val, Nat.mul_comm I.val k,
        Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hk0), Nat.div_eq_of_lt r.isLt, zero_add]))
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk0 : (k : ℝ) ≠ 0), one_mul]
/-- One-dimensional commuting difference identity between `prolongEdge1D` and `prolongNode1D`. -/
theorem prolongEdge1D_diff (m k : ℕ) (hk : 1 ≤ k) (f : Fin (m + 1) → ℝ) (s : Fin (m * k)) :
    prolongEdge1D m k (fun I : Fin m ↦ f I.succ - f I.castSucc) s =
      prolongNode1D m k f s.succ - prolongNode1D m k f s.castSucc := by
  have hk0 : k ≠ 0 := by omega
  have hlt (t : Fin (m * k + 1)) (ht : t.val < m * k) : prolongNode1D m k f t =
      have : t.val / k < m := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hk0)).mpr ht
      (1 - ((t.val % k : ℕ) : ℝ) / k) * f ⟨t.val / k, by omega⟩ +
        (((t.val % k : ℕ) : ℝ) / k) * f ⟨t.val / k + 1, by omega⟩ := by
    dsimp only [prolongNode1D, mk1DLin, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [hk0, Nat.ne_of_lt ht, ↓reduceDIte]
  let q := s.val / k; let r := s.val % k
  have hq : q < m := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hk0)).mpr s.isLt
  have hr : r < k := Nat.mod_lt s.val (Nat.pos_of_ne_zero hk0)
  have hs : s.val = q * k + r := by have := Nat.div_add_mod s.val k; dsimp only [q, r]; linarith
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  dsimp only [prolongEdge1D, mk1DLin, LinearMap.coe_mk, AddHom.coe_mk]; simp only [hk0, ↓reduceDIte]
  rw [hlt s.castSucc s.isLt]; dsimp only [Fin.val_castSucc]; by_cases hrk : r + 1 = k
  · rw [show s.succ = ⟨(q + 1) * k, by nlinarith⟩ from Fin.ext (by simp [Fin.val_succ]; nlinarith),
      prolongNode1D_mul m k hk f ⟨q + 1, by omega⟩]
    have hrR : (r : ℝ) + 1 = k := by exact_mod_cast hrk
    change (k : ℝ)⁻¹ * (f ⟨q + 1, by omega⟩ - f ⟨q, by omega⟩) = f ⟨q + 1, by omega⟩ -
      ((1 - (r : ℝ) / k) * f ⟨q, by omega⟩ + ((r : ℝ) / k) * f ⟨q + 1, by omega⟩)
    field_simp; rw [← hrR]; ring
  · have hslt : s.val + 1 < m * k := by
      have := Nat.mul_le_mul_right k (show q + 1 ≤ m by omega)
      have : (q + 1) * k = q * k + k := by ring
      omega
    have hs' : s.val + 1 = (r + 1) + k * q := by linarith [show q * k = k * q by ring]
    rw [hlt s.succ hslt]; simp only [Fin.val_succ,
      show (s.val + 1) / k = q by rw [hs', Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hk0),
        Nat.div_eq_of_lt (by omega), zero_add], show (s.val + 1) % k = r + 1 by
        rw [hs', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]]
    change (k : ℝ)⁻¹ * (f ⟨q + 1, by omega⟩ - f ⟨q, by omega⟩) = _; push_cast; field_simp; ring
/-- One-dimensional telescoping sum of fine differences across `k` subedges. -/
theorem sumEdge1D_diff (m k : ℕ) (F : Fin (m * k + 1) → ℝ) (I : Fin m) :
    sumEdge1D m k (fun s : Fin (m * k) ↦ F s.succ - F s.castSucc) I =
      F ⟨(I.val + 1) * k, by have := I.isLt; nlinarith⟩ -
        F ⟨I.val * k, by have := I.isLt; nlinarith⟩ := by
  let g : Fin (k + 1) → ℝ := fun r ↦
    F ⟨I.val * k + r.val, by have := I.isLt; have := r.isLt; nlinarith⟩
  have htel : ∑ r : Fin k, (g r.succ - g r.castSucc) = g (Fin.last k) - g 0 := by
    have := Fin.sum_univ_succ g; have := Fin.sum_univ_castSucc g; rw [Finset.sum_sub_distrib]
    linarith
  have hF1 : g (Fin.last k) = F ⟨(I.val + 1) * k, by have := I.isLt; nlinarith⟩ :=
    congrArg F (Fin.ext (by simp; ring))
  have hF0 : g 0 = F ⟨I.val * k, by have := I.isLt; nlinarith⟩ :=
    congrArg F (Fin.ext (by simp))
  dsimp only [sumEdge1D, mk1DLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hF1, ← hF0]
  exact htel
private abbrev tensor2D {α₁ β₁ α₂ β₂ : Type*} (L₁ : (α₁ → ℝ) →ₗ[ℝ] (β₁ → ℝ))
    (L₂ : (α₂ → ℝ) →ₗ[ℝ] (β₂ → ℝ)) : (α₁ × α₂ → ℝ) →ₗ[ℝ] (β₁ × β₂ → ℝ) :=
  mk1DLin (fun f p ↦ L₁ (fun a ↦ L₂ (fun b ↦ f (a, b)) p.2) p.1)
    (fun f₁ f₂ p ↦ by rw [show (fun a ↦ L₂ (fun b ↦ (f₁ + f₂) (a, b)) p.2) = (fun a ↦ L₂
      (fun b ↦ f₁ (a, b)) p.2) + fun a ↦ L₂ (fun b ↦ f₂ (a, b)) p.2 from funext fun a ↦
      congrFun (map_add L₂ _ _) p.2, map_add]; rfl)
    (fun r f p ↦ by rw [show (fun a ↦ L₂ (fun b ↦ (r • f) (a, b)) p.2) = r • fun a ↦ L₂
      (fun b ↦ f (a, b)) p.2 from funext fun a ↦ congrFun (map_smul L₂ r _) p.2, map_smul]; rfl)
private lemma map_eq_zero_of_forall {N M : ℕ} (L : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ))
    (f : Fin (N + 1) → ℝ) (x : Fin (M + 1)) (hf : ∀ a, f a = 0) : L f x = 0 := by
  rw [show f = 0 from funext hf, map_zero]; rfl
private lemma coarse_mul_lt {m k : ℕ} (b : Fin (m - 1)) : (b.val + 1) * k < m * k + 1 := by
  have := b.isLt; have := Nat.mul_le_mul_right k (show b.val + 1 ≤ m by omega); omega
private lemma extendPotential2D_eq {N : ℕ} (ψ : Potential2D N) (G : Fin (N + 1) → Fin (N + 1) → ℝ)
    (h01 : ∀ b, G 0 b = 0) (hl1 : ∀ b, G (Fin.last N) b = 0) (h02 : ∀ a, G a 0 = 0)
    (hl2 : ∀ a, G a (Fin.last N) = 0) (hint : ∀ i j : Fin (N - 1), ψ (i, j) = G ⟨i.val + 1, by
    omega⟩ ⟨j.val + 1, by omega⟩) (a b : Fin (N + 1)) : extendPotential2D N ψ (a, b) = G a b := by
  rcases extend1D_cases N (fun _ ↦ 0) a with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i, rfl, _⟩ <;> [simp [h01];
    simp [hl1]; (rcases extend1D_cases N (fun _ ↦ 0) b with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨j, rfl, _⟩ <;>
      [simp [h02]; simp [hl2]; (rw [extendPotential2D_interior]; exact hint i j)])]
/-- Two-dimensional bilinear nodal interpolation `Q_ψ` on `Potential2D`. -/
noncomputable def prolongPotential2D (m k : ℕ) : Potential2D m →ₗ[ℝ] Potential2D (m * k) :=
  mk1DLin (fun ψ q ↦ tensor2D (prolongNode1D m k) (prolongNode1D m k) (extendPotential2D m ψ)
      (⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩))
    (fun _ _ _ ↦ by rw [map_add, map_add]; rfl) (fun _ _ _ ↦ by rw [map_smul, map_smul]; rfl)
private lemma extendPotential2D_prolongPotential2D {m k : ℕ} (hk : 1 ≤ k) (ψ : Potential2D m)
    (a' b' : Fin (m * k + 1)) : extendPotential2D (m * k) (prolongPotential2D m k ψ) (a', b') =
      prolongNode1D m k (fun a ↦ prolongNode1D m k (fun b ↦ extendPotential2D m ψ (a, b)) b') a' :=
  extendPotential2D_eq _ (fun x y ↦ prolongNode1D m k (fun a ↦ prolongNode1D m k (fun b ↦
    extendPotential2D m ψ (a, b)) y) x)
    (fun y ↦ (prolongNode1D_zero m k hk _).trans (map_eq_zero_of_forall _ _ y
      (extendPotential2D_zero_left m ψ)))
    (fun y ↦ (prolongNode1D_last m k hk _).trans (map_eq_zero_of_forall _ _ y
      (extendPotential2D_last_left m ψ)))
    (fun _ ↦ map_eq_zero_of_forall _ _ _ fun _ ↦
      by rw [prolongNode1D_zero m k hk, extendPotential2D_zero_right])
    (fun _ ↦ map_eq_zero_of_forall _ _ _ fun _ ↦
      by rw [prolongNode1D_last m k hk, extendPotential2D_last_right]) (fun _ _ ↦ rfl) a' b'
/-- Injectivity of `prolongPotential2D m k` for `1 ≤ m` and `1 ≤ k`. -/
theorem prolongPotential2D_injective {m k : ℕ} (_hm : 1 ≤ m) (hk : 1 ≤ k) :
    Function.Injective (prolongPotential2D m k) := fun ψ₁ ψ₂ heq ↦ by
  ext ⟨a, b⟩; simpa only [extendPotential2D_prolongPotential2D hk,
    show (⟨(a.val + 1) * k, coarse_mul_lt a⟩ : Fin (m * k + 1)) =
      ⟨(⟨a.val + 1, by omega⟩ : Fin (m + 1)).val * k, coarse_mul_lt a⟩ from rfl,
    show (⟨(b.val + 1) * k, coarse_mul_lt b⟩ : Fin (m * k + 1)) =
      ⟨(⟨b.val + 1, by omega⟩ : Fin (m + 1)).val * k, coarse_mul_lt b⟩ from rfl,
    prolongNode1D_mul m k hk, extendPotential2D_interior] using congrFun (congrArg
      (extendPotential2D (m * k)) heq) (⟨(a.val + 1) * k, coarse_mul_lt a⟩, ⟨(b.val + 1) * k,
      coarse_mul_lt b⟩)
/-- Two-dimensional kernel-preserving coarse-to-fine transfer `P_Z = K_h Q_ψ`. -/
noncomputable def kernelTransfer2D (m k : ℕ) (h : ℝ) : Potential2D m →ₗ[ℝ] DispSpace 2 (m * k) :=
  (curlDisp2D (m * k) h).comp (prolongPotential2D m k)
/-- Matrix representation of `kernelTransfer2D m k h` in canonical bases. -/
noncomputable def kernelTransferMat2D (m k : ℕ) (h : ℝ) :
    Matrix (Cell 2 (m * k) × Fin 2) (Fin (m - 1) × Fin (m - 1)) ℝ :=
  Matrix.of fun p q ↦ kernelTransfer2D m k h (Pi.single q 1) p.1 p.2
/-- Matrix-vector action of `kernelTransferMat2D m k h`. -/
theorem kernelTransferMat2D_mulVec (m k : ℕ) (h : ℝ) (ψ : Potential2D m)
    (c : Cell 2 (m * k)) (d : Fin 2) :
    ((kernelTransferMat2D m k h) *ᵥ ψ) (c, d) = kernelTransfer2D m k h ψ c d := by
  conv_rhs => rw [show ψ = ∑ q, ψ q • Pi.single q (1 : ℝ) by ext; simp [Pi.single_apply]]
  simp only [mulVec, dotProduct, kernelTransferMat2D, Matrix.of_apply, map_sum, map_smul,
    Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Range inclusion `range(P_Z) ≤ Z_h` in 2D for `1 ≤ m`, `1 ≤ k`, and `0 < h`. -/
theorem range_kernelTransfer2D_le_volumetricKernel {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {h : ℝ} (hh : 0 < h) :
    LinearMap.range (kernelTransfer2D m k h) ≤ volumetricKernel (d := 2) (n := m * k) h := by
  rintro v ⟨ψ, rfl⟩; rw [← range_curlDisp2D_eq_volumetricKernel (by nlinarith) hh]
  exact ⟨prolongPotential2D m k ψ, rfl⟩
/-- Injectivity (full column rank) of `kernelTransfer2D` in 2D. -/
theorem kernelTransfer2D_injective {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (kernelTransfer2D m k h) :=
  (curlDisp2D_injective (m * k) hh).comp (prolongPotential2D_injective hm hk)
/-- Dimension `(m - 1)^2` of the 2D coarse kernel space `range(P_Z)`. -/
theorem finrank_range_kernelTransfer2D {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {h : ℝ} (hh : h ≠ 0) :
    Module.finrank ℝ (LinearMap.range (kernelTransfer2D m k h)) = (m - 1) ^ 2 := by
  rw [LinearMap.finrank_range_of_inj (kernelTransfer2D_injective hm hk hh),
    finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]
private def mapPotential3D {N M : ℕ} (L : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) :
    Potential3D N →ₗ[ℝ] Potential3D M :=
  mk1DLin (fun ψ q ↦ tensor2D L (tensor2D L L) (extendPotential3D N ψ)
      (⟨q.1.val + 1, by omega⟩, ⟨q.2.1.val + 1, by omega⟩, ⟨q.2.2.val + 1, by omega⟩))
    (fun _ _ _ ↦ by rw [map_add, map_add]; rfl) (fun _ _ _ ↦ by rw [map_smul, map_smul]; rfl)
private lemma extendPotential3D_mapPotential3D {N M : ℕ}
    (L : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) (h0 : ∀ f, f 0 = 0 → L f 0 = 0)
    (hl : ∀ f, f (Fin.last N) = 0 → L f (Fin.last M) = 0) (ψ : Potential3D N)
    (a b c : Fin (M + 1)) : extendPotential3D M (mapPotential3D L ψ) (a, b, c) =
      L (fun x ↦ L (fun y ↦ L (fun z ↦ extendPotential3D N ψ (x, y, z)) c) b) a := by
  have hz := map_eq_zero_of_forall L
  rcases extend1D_cases M (fun _ ↦ 0) a with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> [
    exact (extendPotential3D_zero_1 _ _ _ _).trans (h0 _ (hz _ _ fun _ ↦ hz _ _ (by simp))).symm;
    exact (extendPotential3D_last_1 _ _ _ _).trans (hl _ (hz _ _ fun _ ↦ hz _ _ (by simp))).symm;
    rcases extend1D_cases M (fun _ ↦ 0) b with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> [
      exact (extendPotential3D_zero_2 _ _ _ _).trans (hz _ _ fun _ ↦ h0 _ (hz _ _ (by simp))).symm;
      exact (extendPotential3D_last_2 _ _ _ _).trans (hz _ _ fun _ ↦ hl _ (hz _ _ (by simp))).symm;
      rcases extend1D_cases M (fun _ ↦ 0) c with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> [
        exact (extendPotential3D_zero_3 _ _ _ _).trans (hz _ _ fun _ ↦ hz _ _ fun _ ↦ h0 _
          (by simp)).symm;
        exact (extendPotential3D_last_3 _ _ _ _).trans (hz _ _ fun _ ↦ hz _ _ fun _ ↦ hl _
          (by simp)).symm;
        exact (extendPotential3D_interior _ _ _ _ _).trans rfl]]]
/-- Three-dimensional trilinear nodal interpolation `Q_ψ` on `Potential3D`. -/
noncomputable def prolongPotential3D (m k : ℕ) : Potential3D m →ₗ[ℝ] Potential3D (m * k) :=
  mapPotential3D (prolongNode1D m k)
private lemma extendPotential3D_prolongPotential3D {m k : ℕ} (hk : 1 ≤ k) (ψ : Potential3D m)
    (a' b' c' : Fin (m * k + 1)) : extendPotential3D (m * k) (prolongPotential3D m k ψ)
      (a', b', c') = prolongNode1D m k (fun a ↦ prolongNode1D m k (fun b ↦ prolongNode1D m k
        (fun c ↦ extendPotential3D m ψ (a, b, c)) c') b') a' :=
  extendPotential3D_mapPotential3D (prolongNode1D m k)
    (fun f hf ↦ (prolongNode1D_zero m k hk f).trans hf)
    (fun f hf ↦ (prolongNode1D_last m k hk f).trans hf) ψ a' b' c'
private noncomputable def prolongRevEdge1D (m k : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin (m * k) → ℝ) :=
  mk1DLin (fun g s ↦ prolongEdge1D m k (fun I ↦ g (Fin.rev I)) (Fin.rev s))
    (fun _ _ s ↦ congrFun (map_add (prolongEdge1D m k) _ _) (Fin.rev s))
    (fun c _ s ↦ congrFun (map_smul (prolongEdge1D m k) c _) (Fin.rev s))
private def sumRevEdge1D (m k : ℕ) : (Fin (m * k) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  mk1DLin (fun e I ↦ sumEdge1D m k (fun s ↦ e (Fin.rev s)) (Fin.rev I))
    (fun _ _ I ↦ congrFun (map_add (sumEdge1D m k) _ _) (Fin.rev I))
    (fun c _ I ↦ congrFun (map_smul (sumEdge1D m k) c _) (Fin.rev I))
private lemma matL_sum_rev_diff {N : ℕ} (f : Fin (N + 1) → ℝ) (i : Fin N) :
    ∑ a : Fin (N + 1), matL N i a * f a = f (Fin.rev i.succ) - f (Fin.rev i.castSucc) := by
  simpa [Fin.rev_rev] using matL_mulVec_comp_rev N (fun x ↦ f (Fin.rev x)) i
private lemma rev_rev_succ {N : ℕ} (s : Fin N) : Fin.rev (Fin.rev s).succ = s.castSucc := by
  ext; simp [Fin.val_rev]; omega
private lemma rev_rev_castSucc {N : ℕ} (s : Fin N) : Fin.rev (Fin.rev s).castSucc = s.succ := by
  ext; simp [Fin.val_rev]; omega
private lemma prolongRevEdge1D_matL (m k : ℕ) (hk : 1 ≤ k) (f : Fin (m + 1) → ℝ)
    (s : Fin (m * k)) : prolongRevEdge1D m k (fun I ↦ ∑ a, matL m I a * f a) s =
      ∑ a', matL (m * k) s a' * prolongNode1D m k f a' := by
  change prolongEdge1D m k (fun I ↦ ∑ a, matL m (Fin.rev I) a * f a) (Fin.rev s) = _
  rw [show (fun I : Fin m ↦ ∑ a, matL m (Fin.rev I) a * f a) =
        -(fun I : Fin m ↦ f I.succ - f I.castSucc) from funext fun I ↦ by
      rw [Pi.neg_apply, matL_sum_rev_diff, rev_rev_succ, rev_rev_castSucc]
      ring,
    map_neg, Pi.neg_apply, prolongEdge1D_diff m k hk f (Fin.rev s), matL_sum_rev_diff,
    ← rev_rev_succ s, Fin.rev_rev, ← rev_rev_castSucc s, Fin.rev_rev]; ring
private lemma sumRevEdge1D_prolongRevEdge1D (m k : ℕ) (hk : 1 ≤ k) (g : Fin m → ℝ) :
    sumRevEdge1D m k (prolongRevEdge1D m k g) = g := by
  ext I; change sumEdge1D m k (fun s ↦ prolongEdge1D m k (fun J ↦ g (Fin.rev J))
    (Fin.rev (Fin.rev s))) (Fin.rev I) = g I
  simp_rw [Fin.rev_rev]; rw [sumEdge1D_prolongEdge1D m k hk, Fin.rev_rev]
private lemma sumRevEdge1D_matL (m k : ℕ) (F : Fin (m * k + 1) → ℝ) (I : Fin m) :
    sumRevEdge1D m k (fun s ↦ ∑ a', matL (m * k) s a' * F a') I =
      ∑ a, matL m I a * F ⟨a.val * k, by have := a.isLt; nlinarith⟩ := by
  change sumEdge1D m k (fun s ↦ ∑ a', matL (m * k) (Fin.rev s) a' * F a') (Fin.rev I) = _
  rw [show (fun s : Fin (m * k) ↦ ∑ a', matL (m * k) (Fin.rev s) a' * F a') =
        -(fun s : Fin (m * k) ↦ F s.succ - F s.castSucc) from funext fun s ↦ by
      rw [Pi.neg_apply, matL_sum_rev_diff, rev_rev_succ, rev_rev_castSucc]
      ring,
    map_neg, Pi.neg_apply, sumEdge1D_diff, matL_sum_rev_diff,
    show (⟨((Fin.rev I).val + 1) * k, by have := (Fin.rev I).isLt; nlinarith⟩ :
        Fin (m * k + 1)) = ⟨(Fin.rev I.castSucc).val * k, by
        have := (Fin.rev I.castSucc).isLt; nlinarith⟩ from
      Fin.ext (by simp [Fin.val_rev]; omega),
    show (⟨(Fin.rev I).val * k, by have := (Fin.rev I).isLt; nlinarith⟩ :
        Fin (m * k + 1)) = ⟨(Fin.rev I.succ).val * k, by
        have := (Fin.rev I.succ).isLt; nlinarith⟩ from
      Fin.ext (by simp [Fin.val_rev])]; ring
private abbrev prolongSliceLinear {α₁ β₁ α₂ β₂ α₃ β₃ ι β γ : Type} (m : ℕ)
    (embed : ι → Fin (m - 1) × Fin (m - 1) → β) (L₁ : (α₁ → ℝ) →ₗ[ℝ] (β₁ → ℝ))
    (L₂ : (α₂ → ℝ) →ₗ[ℝ] (β₂ → ℝ)) (L₃ : (α₃ → ℝ) →ₗ[ℝ] (β₃ → ℝ)) (proj : γ → β₁ × β₂ × β₃)
    (emb2 : α₁ × α₂ × α₃ → ι × (Fin (m + 1) × Fin (m + 1))) : (β → ℝ) →ₗ[ℝ] (γ → ℝ) :=
  mk1DLin (fun e q ↦ tensor2D L₁ (tensor2D L₂ L₃)
      (fun r ↦ extendPotential2D m (fun t ↦ e (embed (emb2 r).1 t)) (emb2 r).2) (proj q))
    (fun e₁ e₂ q ↦ by rw [show (fun r : α₁ × α₂ × α₃ ↦ extendPotential2D m (fun t ↦ (e₁ + e₂)
        (embed (emb2 r).1 t)) (emb2 r).2) = (fun r ↦ extendPotential2D m (fun t ↦ e₁ (embed
        (emb2 r).1 t)) (emb2 r).2) + fun r ↦ extendPotential2D m (fun t ↦ e₂ (embed
        (emb2 r).1 t)) (emb2 r).2 from funext fun r ↦ congrFun (map_add (extendPotential2D m) _ _)
        (emb2 r).2, map_add]; rfl)
    (fun c e q ↦ by rw [show (fun r : α₁ × α₂ × α₃ ↦ extendPotential2D m (fun t ↦ (c • e)
        (embed (emb2 r).1 t)) (emb2 r).2) = c • fun r ↦ extendPotential2D m (fun t ↦ e (embed
        (emb2 r).1 t)) (emb2 r).2 from funext fun r ↦ congrFun (map_smul (extendPotential2D m) c
        _) (emb2 r).2, map_smul]; rfl)
private abbrev prod3Lin {A₁ A₂ A₃ B₁ B₂ B₃ : Type} [AddCommGroup A₁] [Module ℝ A₁]
    [AddCommGroup A₂] [Module ℝ A₂] [AddCommGroup A₃] [Module ℝ A₃] [AddCommGroup B₁]
    [Module ℝ B₁] [AddCommGroup B₂] [Module ℝ B₂] [AddCommGroup B₃] [Module ℝ B₃]
    (L₁ : A₁ →ₗ[ℝ] B₁) (L₂ : A₂ →ₗ[ℝ] B₂) (L₃ : A₃ →ₗ[ℝ] B₃) :
    (A₁ × A₂ × A₃) →ₗ[ℝ] (B₁ × B₂ × B₃) :=
  ⟨⟨fun e ↦ (L₁ e.1, L₂ e.2.1, L₃ e.2.2), fun _ _ ↦ Prod.ext (map_add L₁ _ _)
    (Prod.ext (map_add L₂ _ _) (map_add L₃ _ _))⟩, fun r _ ↦
      Prod.ext (map_smul L₁ r _) (Prod.ext (map_smul L₂ r _) (map_smul L₃ r _))⟩
/-- Nested lowest-order 3D edge transfer `Q_e : Edge3D m →ₗ[ℝ] Edge3D (m * k)`. -/
noncomputable def prolongEdge3D (m k : ℕ) : Edge3D m →ₗ[ℝ] Edge3D (m * k) :=
  let sh : Fin (m * k - 1) → Fin (m * k + 1) := fun b ↦ ⟨b.val + 1, by omega⟩
  prod3Lin
    (prolongSliceLinear m (fun (i : Fin m) t ↦ (i, t.1, t.2)) (prolongRevEdge1D m k)
      (prolongNode1D m k) (prolongNode1D m k) (fun p ↦ (p.1, sh p.2.1, sh p.2.2))
      (fun r ↦ (r.1, (r.2.1, r.2.2))))
    (prolongSliceLinear m (fun (j : Fin m) t ↦ (t.1, j, t.2)) (prolongNode1D m k)
      (prolongRevEdge1D m k) (prolongNode1D m k) (fun p ↦ (sh p.1, p.2.1, sh p.2.2))
      (fun r ↦ (r.2.1, (r.1, r.2.2))))
    (prolongSliceLinear m (fun (l : Fin m) t ↦ (t.1, t.2, l)) (prolongNode1D m k)
      (prolongNode1D m k) (prolongRevEdge1D m k) (fun p ↦ (sh p.1, sh p.2.1, p.2.2))
      (fun r ↦ (r.2.2, (r.1, r.2.1))))
private lemma fine_idx_lt {m k : ℕ} (hk : 1 ≤ k) (b : Fin (m - 1)) :
    (b.val + 1) * k - 1 < m * k - 1 := by
  have hm : 1 ≤ m := by have := b.isLt; omega
  have := Nat.mul_le_mul_right k (show b.val + 1 ≤ m - 1 by have := b.isLt; omega)
  have : (m - 1) * k + k = m * k := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
  have := Nat.mul_pos (show 0 < b.val + 1 by omega) hk; omega
private lemma fine_succ_eq {m k : ℕ} (hk : 1 ≤ k) (b : Fin (m - 1)) :
    (⟨((b.val + 1) * k - 1) + 1, by have := fine_idx_lt hk b; omega⟩ : Fin (m * k + 1)) =
      ⟨(b.val + 1) * k, coarse_mul_lt b⟩ := by
  have : 1 ≤ (b.val + 1) * k := Nat.mul_pos (by omega) hk; ext; dsimp; omega
private lemma prolongNode1D_interior_mul {m k : ℕ} (hk : 1 ≤ k) (f : Fin (m + 1) → ℝ)
    (b : Fin (m - 1)) : prolongNode1D m k f ⟨((b.val + 1) * k - 1) + 1,
      by have := fine_idx_lt hk b; omega⟩ = f ⟨b.val + 1, by omega⟩ := by
  rw [fine_succ_eq hk b]; exact prolongNode1D_mul m k hk f ⟨b.val + 1, by omega⟩
private abbrev sumSliceLinear {α β : Type} (m k : ℕ)
    (slice : (hk : 1 ≤ k) → α → Fin (m * k) → β) (idx : α → Fin m) : (β → ℝ) →ₗ[ℝ] (α → ℝ) :=
  mk1DLin (fun f q ↦ if hk : 1 ≤ k then sumRevEdge1D m k (fun s ↦ f (slice hk q s)) (idx q)
      else 0)
    (fun _ _ _ ↦ by dsimp only [Pi.add_apply]; split_ifs <;>
      [exact congrFun (map_add (sumRevEdge1D m k) _ _) _; simp])
    (fun _ _ _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;>
      [exact congrFun (map_smul (sumRevEdge1D m k) _ _) _; simp])
/-- Coarse-edge summation operator restricting fine 3D edge cochains to `Edge3D m`. -/
def sumCoarseEdge3D (m k : ℕ) : Edge3D (m * k) →ₗ[ℝ] Edge3D m :=
  prod3Lin
    (sumSliceLinear m k (fun hk (q : Fin m × Fin (m - 1) × Fin (m - 1)) i ↦ (i,
      ⟨(q.2.1.val + 1) * k - 1, fine_idx_lt hk q.2.1⟩,
      ⟨(q.2.2.val + 1) * k - 1, fine_idx_lt hk q.2.2⟩)) Prod.fst)
    (sumSliceLinear m k (fun hk (q : Fin (m - 1) × Fin m × Fin (m - 1)) j ↦
      (⟨(q.1.val + 1) * k - 1, fine_idx_lt hk q.1⟩, j,
        ⟨(q.2.2.val + 1) * k - 1, fine_idx_lt hk q.2.2⟩)) (fun q ↦ q.2.1))
    (sumSliceLinear m k (fun hk (q : Fin (m - 1) × Fin (m - 1) × Fin m) l ↦
      (⟨(q.1.val + 1) * k - 1, fine_idx_lt hk q.1⟩,
        ⟨(q.2.1.val + 1) * k - 1, fine_idx_lt hk q.2.1⟩, l)) (fun q ↦ q.2.2))
/-- Coarse-edge summation left-inverts `prolongEdge3D`: summing `Q_e e_H` over the `k` fine
subedges of each coarse edge recovers `e_H`. -/
theorem prolongEdge3D_edge_sum {m k : ℕ} (_hm : 1 ≤ m) (hk : 1 ≤ k) :
    (sumCoarseEdge3D m k).comp (prolongEdge3D m k) = LinearMap.id := by
  refine LinearMap.ext fun e ↦ ?_; ext ⟨i, b, c⟩ <;> dsimp only [LinearMap.comp_apply,
    LinearMap.id_apply, sumCoarseEdge3D, prod3Lin, sumSliceLinear, mk1DLin, LinearMap.coe_mk,
    AddHom.coe_mk] <;> simp only [hk, ↓reduceDIte]
  · rw [show (fun s ↦ (prolongEdge3D m k e).1 (s, ⟨(b.val + 1) * k - 1, fine_idx_lt hk b⟩,
        ⟨(c.val + 1) * k - 1, fine_idx_lt hk c⟩)) = prolongRevEdge1D m k (fun iC ↦ e.1 (iC, b, c))
      from funext fun s ↦ by
        dsimp only [prolongEdge3D, prod3Lin, prolongSliceLinear, tensor2D, mk1DLin,
          LinearMap.coe_mk, AddHom.coe_mk]
        exact congrFun (congrArg (prolongRevEdge1D m k) (funext fun _ ↦ by
          rw [prolongNode1D_interior_mul hk, prolongNode1D_interior_mul hk]
          exact extendPotential2D_interior _ _ _ _)) s, sumRevEdge1D_prolongRevEdge1D m k hk]
  · rw [show (fun s ↦ (prolongEdge3D m k e).2.1 (⟨(i.val + 1) * k - 1, fine_idx_lt hk i⟩, s,
        ⟨(c.val + 1) * k - 1, fine_idx_lt hk c⟩)) = prolongRevEdge1D m k (fun jC ↦ e.2.1 (i, jC, c))
      from funext fun s ↦ by
        dsimp only [prolongEdge3D, prod3Lin, prolongSliceLinear, tensor2D, mk1DLin,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [prolongNode1D_interior_mul hk]
        exact congrFun (congrArg (prolongRevEdge1D m k) (funext fun _ ↦ by
          rw [prolongNode1D_interior_mul hk]
          exact extendPotential2D_interior _ _ _ _)) s, sumRevEdge1D_prolongRevEdge1D m k hk]
  · rw [show (fun s ↦ (prolongEdge3D m k e).2.2 (⟨(i.val + 1) * k - 1, fine_idx_lt hk i⟩,
        ⟨(b.val + 1) * k - 1, fine_idx_lt hk b⟩, s)) = prolongRevEdge1D m k
        (fun lC ↦ e.2.2 (i, b, lC)) from funext fun s ↦ by
        dsimp only [prolongEdge3D, prod3Lin, prolongSliceLinear, tensor2D, mk1DLin,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [prolongNode1D_interior_mul hk, prolongNode1D_interior_mul hk]
        exact congrFun (congrArg (prolongRevEdge1D m k) (funext fun _ ↦
          extendPotential2D_interior _ _ _ _)) s, sumRevEdge1D_prolongRevEdge1D m k hk]
private lemma prolongNode1D_sum_mul {ι : Type*} [Fintype ι] (m k : ℕ) (w : ι → ℝ)
    (g : ι → Fin (m + 1) → ℝ) (x : Fin (m * k + 1)) :
    prolongNode1D m k (fun b ↦ ∑ a, w a * g a b) x = ∑ a, w a * prolongNode1D m k (g a) x := by
  rw [show (fun b ↦ ∑ a, w a * g a b) = ∑ a : ι, w a • g a by
    ext; simp [Finset.sum_apply, smul_eq_mul], map_sum]
  simp [Finset.sum_apply, map_smul, smul_eq_mul]
private lemma extendPotential2D_grad_aux {n : ℕ} (a b : Fin (n + 1))
    (f : Fin (n - 1) × Fin (n - 1) → ℝ) (v : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hf : ∀ i j : Fin (n - 1), f (i, j) = v ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
    (h01 : ∀ y, v 0 y = 0) (hl1 : ∀ y, v (Fin.last n) y = 0)
    (h02 : ∀ x, v x 0 = 0) (hl2 : ∀ x, v x (Fin.last n) = 0) :
    extendPotential2D n f (a, b) = v a b := by
  rcases extend1D_cases n (fun _ ↦ 0) a with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i, rfl, _⟩ <;> [
    simp [h01]; simp [hl1]; rcases extend1D_cases n (fun _ ↦ 0) b with ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨j, rfl, _⟩ <;> [simp [h02]; simp [hl2]; (rw [extendPotential2D_interior]; exact hf i j)]]
/-- Commuting relation `Q_e ∘ ∇_H = ∇_h ∘ Q_ψ` between 3D edge and nodal prolongations. -/
theorem prolongEdge3D_comp_grad3D {m k : ℕ} (_hm : 1 ≤ m) (hk : 1 ≤ k) :
    (prolongEdge3D m k).comp (grad3D m) = (grad3D (m * k)).comp (prolongPotential3D m k) := by
  have hx {n : ℕ} (ψ : Potential3D n) (i : Fin n) (b c : Fin (n + 1)) :
      extendEdgeX n (grad3D n ψ).1 i b c = ∑ a, matL n i a * extendPotential3D n ψ (a, b, c) :=
    extendPotential2D_grad_aux b c (fun p ↦ (grad3D n ψ).1 (i, p.1, p.2))
      (fun b' c' ↦ ∑ a, matL n i a * extendPotential3D n ψ (a, b', c')) (fun _ _ ↦ rfl)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hy {n : ℕ} (ψ : Potential3D n) (a : Fin (n + 1)) (j : Fin n) (c : Fin (n + 1)) :
      extendEdgeY n (grad3D n ψ).2.1 a j c = ∑ b, matL n j b * extendPotential3D n ψ (a, b, c) :=
    extendPotential2D_grad_aux a c (fun p ↦ (grad3D n ψ).2.1 (p.1, j, p.2))
      (fun a' c' ↦ ∑ b, matL n j b * extendPotential3D n ψ (a', b, c')) (fun _ _ ↦ rfl)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hz {n : ℕ} (ψ : Potential3D n) (a b : Fin (n + 1)) (l : Fin n) :
      extendEdgeZ n (grad3D n ψ).2.2 a b l = ∑ c, matL n l c * extendPotential3D n ψ (a, b, c) :=
    extendPotential2D_grad_aux a b (fun p ↦ (grad3D n ψ).2.2 (p.1, p.2, l))
      (fun a' b' ↦ ∑ c, matL n l c * extendPotential3D n ψ (a', b', c)) (fun _ _ ↦ rfl)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  refine LinearMap.ext fun ψ ↦ ?_; ext ⟨i, b, c⟩ <;> dsimp only [LinearMap.comp_apply]
  · change prolongRevEdge1D m k (fun iC ↦ prolongNode1D m k (fun bC ↦ prolongNode1D m k
        (fun cC ↦ extendEdgeX m (grad3D m ψ).1 iC bC cC) ⟨c.val + 1, by omega⟩)
        ⟨b.val + 1, by omega⟩) i = ∑ a, matL (m * k) i a *
      extendPotential3D (m * k) (prolongPotential3D m k ψ) (a, ⟨b.val + 1, _⟩, ⟨c.val + 1, _⟩)
    simp_rw [extendPotential3D_prolongPotential3D hk, hx, prolongNode1D_sum_mul]
    rw [prolongRevEdge1D_matL m k hk]
  · change prolongNode1D m k (fun aC ↦ prolongRevEdge1D m k (fun jC ↦ prolongNode1D m k
        (fun cC ↦ extendEdgeY m (grad3D m ψ).2.1 aC jC cC) ⟨c.val + 1, by omega⟩) b)
        ⟨i.val + 1, by omega⟩ = ∑ y, matL (m * k) b y *
      extendPotential3D (m * k) (prolongPotential3D m k ψ) (⟨i.val + 1, _⟩, y, ⟨c.val + 1, _⟩)
    simp_rw [extendPotential3D_prolongPotential3D hk, hy, prolongNode1D_sum_mul]
    rw [show (fun a ↦ prolongRevEdge1D m k (fun j ↦ ∑ bC, matL m j bC * prolongNode1D m k
          (fun cC ↦ extendPotential3D m ψ (a, bC, cC)) ⟨c.val + 1, by omega⟩) b) =
        fun a ↦ ∑ x, matL (m * k) b x * prolongNode1D m k (fun bC ↦ prolongNode1D m k
          (fun cC ↦ extendPotential3D m ψ (a, bC, cC)) ⟨c.val + 1, by omega⟩) x from
      funext fun _ ↦ prolongRevEdge1D_matL m k hk _ b, prolongNode1D_sum_mul]
  · change prolongNode1D m k (fun aC ↦ prolongNode1D m k (fun bC ↦ prolongRevEdge1D m k
        (fun kC ↦ extendEdgeZ m (grad3D m ψ).2.2 aC bC kC) c) ⟨b.val + 1, by omega⟩)
        ⟨i.val + 1, by omega⟩ = ∑ z, matL (m * k) c z *
      extendPotential3D (m * k) (prolongPotential3D m k ψ) (⟨i.val + 1, _⟩, ⟨b.val + 1, _⟩, z)
    simp_rw [extendPotential3D_prolongPotential3D hk, hz,
      show ∀ a bC, prolongRevEdge1D m k (fun l ↦ ∑ cC, matL m l cC * extendPotential3D m ψ
          (a, bC, cC)) c = ∑ x, matL (m * k) c x * prolongNode1D m k
          (fun cC ↦ extendPotential3D m ψ (a, bC, cC)) x from
        fun _ _ ↦ prolongRevEdge1D_matL m k hk _ c, prolongNode1D_sum_mul]
private abbrev restrictNode1D (m k : ℕ) : (Fin (m * k + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
  mk1DLin (fun F a ↦ F ⟨a.val * k, by have := a.isLt; nlinarith⟩) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
private def restrictPotential3D (m k : ℕ) : Potential3D (m * k) →ₗ[ℝ] Potential3D m :=
  mapPotential3D (restrictNode1D m k)
private lemma extendPotential3D_restrictPotential3D {m k : ℕ} (ψ : Potential3D (m * k))
    (a b c : Fin (m + 1)) : extendPotential3D m (restrictPotential3D m k ψ) (a, b, c) =
      extendPotential3D (m * k) ψ (⟨a.val * k, by have := a.isLt; nlinarith⟩,
        ⟨b.val * k, by have := b.isLt; nlinarith⟩, ⟨c.val * k, by have := c.isLt; nlinarith⟩) :=
  extendPotential3D_mapPotential3D (restrictNode1D m k)
    (fun F hf ↦ (congrArg F (Fin.ext (by simp))).trans hf)
    (fun F hf ↦ (congrArg F (Fin.ext (by simp))).trans hf) ψ a b c
private lemma grad3D_fst (n : ℕ) (ψ : Potential3D n) (i : Fin n) (b c : Fin (n - 1)) :
    (grad3D n ψ).1 (i, b, c) = ∑ a, matL n i a * extendPotential3D n ψ
      (a, ⟨(b : ℕ) + 1, by omega⟩, ⟨(c : ℕ) + 1, by omega⟩) := rfl
private lemma grad3D_snd_fst (n : ℕ) (ψ : Potential3D n) (i : Fin (n - 1)) (b : Fin n)
    (c : Fin (n - 1)) : (grad3D n ψ).2.1 (i, b, c) = ∑ a, matL n b a * extendPotential3D n ψ
      (⟨(i : ℕ) + 1, by omega⟩, a, ⟨(c : ℕ) + 1, by omega⟩) := rfl
private lemma grad3D_snd_snd (n : ℕ) (ψ : Potential3D n) (i b : Fin (n - 1)) (c : Fin n) :
    (grad3D n ψ).2.2 (i, b, c) = ∑ a, matL n c a * extendPotential3D n ψ
      (⟨(i : ℕ) + 1, by omega⟩, ⟨(b : ℕ) + 1, by omega⟩, a) := rfl
private lemma sumCoarseEdge3D_grad3D {m k : ℕ} (_hm : 1 ≤ m) (hk : 1 ≤ k)
    (ψ : Potential3D (m * k)) :
    sumCoarseEdge3D m k (grad3D (m * k) ψ) = grad3D m (restrictPotential3D m k ψ) := by
  ext ⟨i, b, c⟩ <;> dsimp only [sumCoarseEdge3D, prod3Lin, sumSliceLinear, mk1DLin,
    LinearMap.coe_mk, AddHom.coe_mk] <;> simp only [hk, ↓reduceDIte]
  · rw [show (fun s ↦ (grad3D (m * k) ψ).1 (s, ⟨(b.val + 1) * k - 1, fine_idx_lt hk b⟩,
        ⟨(c.val + 1) * k - 1, fine_idx_lt hk c⟩)) = fun s ↦ ∑ a', matL (m * k) s a' *
        extendPotential3D (m * k) ψ (a', ⟨(b.val + 1) * k, coarse_mul_lt b⟩,
          ⟨(c.val + 1) * k, coarse_mul_lt c⟩) from funext fun _ ↦ by
        rw [grad3D_fst]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [fine_succ_eq hk b, fine_succ_eq hk c],
      sumRevEdge1D_matL, grad3D_fst]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [extendPotential3D_restrictPotential3D]
  · rw [show (fun s ↦ (grad3D (m * k) ψ).2.1 (⟨(i.val + 1) * k - 1, fine_idx_lt hk i⟩, s,
        ⟨(c.val + 1) * k - 1, fine_idx_lt hk c⟩)) = fun s ↦ ∑ b', matL (m * k) s b' *
        extendPotential3D (m * k) ψ (⟨(i.val + 1) * k, coarse_mul_lt i⟩, b',
          ⟨(c.val + 1) * k, coarse_mul_lt c⟩) from funext fun _ ↦ by
        rw [grad3D_snd_fst]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [fine_succ_eq hk i, fine_succ_eq hk c],
      sumRevEdge1D_matL, grad3D_snd_fst]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [extendPotential3D_restrictPotential3D]
  · rw [show (fun s ↦ (grad3D (m * k) ψ).2.2 (⟨(i.val + 1) * k - 1, fine_idx_lt hk i⟩,
        ⟨(b.val + 1) * k - 1, fine_idx_lt hk b⟩, s)) = fun s ↦ ∑ c', matL (m * k) s c' *
        extendPotential3D (m * k) ψ (⟨(i.val + 1) * k, coarse_mul_lt i⟩,
          ⟨(b.val + 1) * k, coarse_mul_lt b⟩, c') from funext fun _ ↦ by
        rw [grad3D_snd_snd]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [fine_succ_eq hk i, fine_succ_eq hk b],
      sumRevEdge1D_matL, grad3D_snd_snd]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [extendPotential3D_restrictPotential3D]

/-! ### 3. Tree–Cotree Gauge, 3D Kernel Transfer, and Gauge Surjectivity -/
/-- Space of 3D cotree edge degrees of freedom (`x`-edges at `i = m - 1` plus `y, z`-edges). -/
abbrev CotreeEdge3D (m : ℕ) := (Fin (m - 1) × Fin (m - 1) → ℝ) ×
  (Fin (m - 1) × Fin m × Fin (m - 1) → ℝ) × (Fin (m - 1) × Fin (m - 1) × Fin m → ℝ)
/-- Tree-cotree gauge injection `G_H` placing cotree `x`-edges at `i = m - 1`. -/
def gaugeInject3D (m : ℕ) : CotreeEdge3D m →ₗ[ℝ] Edge3D m :=
  prod3Lin (mk1DLin (fun cx q ↦ if (q.1 : ℕ) = m - 1 then cx (q.2.1, q.2.2) else 0)
    (fun _ _ _ ↦ by dsimp only [Pi.add_apply]; split_ifs <;> simp)
    (fun _ _ _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp))
    LinearMap.id LinearMap.id
private lemma zero_of_grad3D_eq_gaugeInject3D {m : ℕ} (hm : 1 ≤ m) {ψ : Potential3D m}
    {c : CotreeEdge3D m} (h : grad3D m ψ = gaugeInject3D m c) : c = 0 := by
  have hx (i : Fin m) (hi : (i : ℕ) < m - 1) (b c' : Fin (m - 1)) :
      (grad3D m ψ).1 (i, b, c') = 0 := by
    have h1 : (grad3D m ψ).1 (i, b, c') = if (i : ℕ) = m - 1 then c.1 (b, c') else 0 :=
      congrFun (congrArg Prod.fst h) (i, b, c')
    rwa [ite_eq_right_iff.mpr fun e ↦ by omega] at h1
  have hψ0 : ψ = 0 := by
    ext ⟨a, b, c'⟩; rw [Pi.zero_apply]; have hind : ∀ t (ht : t < m), extendPotential3D m ψ
        (⟨m - t, by omega⟩, ⟨(b : ℕ) + 1, by omega⟩, ⟨(c' : ℕ) + 1, by omega⟩) = 0 := fun t ↦ by
      induction t with
      | zero =>
        intro _; rw [show (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp)]
        exact extendPotential3D_last_1 m ψ _ _
      | succ t ih =>
        intro ht; have htm : t < m - 1 := by omega
        have hxi := hx ⟨t, by omega⟩ htm b c'
        change ∑ a, matL m ⟨t, by omega⟩ a * extendPotential3D m ψ (a, _, _) = 0 at hxi
        rw [matL_sum_rev_diff,
          show (Fin.rev (⟨t, by omega⟩ : Fin m).succ : Fin (m + 1)) = ⟨m - (t + 1), by omega⟩ from
            Fin.ext (by simp [Fin.val_rev]),
          show (Fin.rev (⟨t, by omega⟩ : Fin m).castSucc : Fin (m + 1)) = ⟨m - t, by omega⟩ from
            Fin.ext (by simp [Fin.val_rev]), ih (by omega), sub_zero] at hxi; exact hxi
    have ha := hind (m - 1 - (a : ℕ)) (by omega)
    rwa [show (⟨m - (m - 1 - (a : ℕ)), by omega⟩ : Fin (m + 1)) = ⟨(a : ℕ) + 1, by omega⟩ from
      Fin.ext (by dsimp; omega), extendPotential3D_interior] at ha
  rw [hψ0, map_zero] at h; ext ⟨b, c'⟩
  · simpa [gaugeInject3D, prod3Lin, mk1DLin] using
      (congrFun (congrArg Prod.fst h) (⟨m - 1, by omega⟩, b, c')).symm
  · simpa [gaugeInject3D, prod3Lin] using (congrFun (congrArg (fun e ↦ e.2.1) h) (b, c')).symm
  · simpa [gaugeInject3D, prod3Lin] using (congrFun (congrArg (fun e ↦ e.2.2) h) (b, c')).symm
/-- Three-dimensional kernel-preserving coarse-to-fine transfer `P_Z = K_h Q_e G_H`. -/
noncomputable def kernelTransfer3D (m k : ℕ) (h : ℝ) :
    CotreeEdge3D m →ₗ[ℝ] DispSpace 3 (m * k) :=
  (curlDisp3D (m * k) h).comp ((prolongEdge3D m k).comp (gaugeInject3D m))
/-- Range inclusion `range(P_Z) ≤ Z_h` in 3D for `1 ≤ m`, `1 ≤ k`, and `0 < h`. -/
theorem range_kernelTransfer3D_le_volumetricKernel {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {h : ℝ} (hh : 0 < h) :
    LinearMap.range (kernelTransfer3D m k h) ≤ volumetricKernel (d := 3) (n := m * k) h := by
  rintro v ⟨c, rfl⟩; rw [← range_curlDisp3D_eq_volumetricKernel (by nlinarith) hh]
  exact ⟨prolongEdge3D m k (gaugeInject3D m c), rfl⟩
/-- Injectivity (full column rank) of `kernelTransfer3D` in 3D. -/
theorem kernelTransfer3D_injective {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (kernelTransfer3D m k h) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc; rw [LinearMap.mem_ker] at hc
  have hker : prolongEdge3D m k (gaugeInject3D m c) ∈ LinearMap.ker (curl3D (m * k) h) :=
    (disp3DToTriple (m * k)).symm.injective (by rw [map_zero]; exact hc)
  rw [ker_curl3D_eq_range_grad3D (m * k) hh] at hker; obtain ⟨ψ_h, hgrad⟩ := hker
  have hsum := LinearMap.congr_fun (prolongEdge3D_edge_sum hm hk) (gaugeInject3D m c)
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← hgrad, sumCoarseEdge3D_grad3D hm hk] at hsum
  exact zero_of_grad3D_eq_gaugeInject3D hm hsum
/-- Factored dimension `(m - 1)^2 * (2 * m + 1)` of the 3D coarse kernel space `range(P_Z)`. -/
theorem finrank_range_kernelTransfer3D {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {h : ℝ} (hh : h ≠ 0) :
    Module.finrank ℝ (LinearMap.range (kernelTransfer3D m k h)) = (m - 1) ^ 2 * (2 * m + 1) := by
  rw [LinearMap.finrank_range_of_inj (kernelTransfer3D_injective hm hk hh)]
  simp only [finrank_prod, finrank_pi, Fintype.card_prod, Fintype.card_fin]; ring
/-- Polynomial dimension `2 * m^3 - 3 * m^2 + 1` of the 3D coarse kernel for `2 ≤ m`. -/
theorem finrank_range_kernelTransfer3D_of_two_le {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    {h : ℝ} (hh : h ≠ 0) :
    Module.finrank ℝ (LinearMap.range (kernelTransfer3D m k h)) = 2 * m ^ 3 - 3 * m ^ 2 + 1 := by
  rw [finrank_range_kernelTransfer3D (by omega) hk hh, factored_dim_eq_poly hm]
/-- Gauge surjectivity: `range(K_h ∘ G_h) = Z_h` in 3D for `1 ≤ n` and `0 < h`. -/
theorem range_curlDisp3D_comp_gaugeInject3D_eq_volumetricKernel {n : ℕ} (hn : 1 ≤ n)
    {h : ℝ} (hh : 0 < h) :
    LinearMap.range ((curlDisp3D n h).comp (gaugeInject3D n)) =
      volumetricKernel (d := 3) (n := n) h := by
  have hinj : Function.Injective ((curlDisp3D n h).comp (gaugeInject3D n)) := fun c₁ c₂ hEq ↦ by
    have h0 : curlDisp3D n h (gaugeInject3D n (c₁ - c₂)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]; exact hEq
    have hker : gaugeInject3D n (c₁ - c₂) ∈ LinearMap.ker (curl3D n h) :=
      (disp3DToTriple n).symm.injective (by rw [map_zero]; exact h0)
    rw [ker_curl3D_eq_range_grad3D n hh.ne'] at hker; obtain ⟨ψ, hgrad⟩ := hker
    exact sub_eq_zero.mp (zero_of_grad3D_eq_gaugeInject3D hn hgrad)
  refine Submodule.eq_of_le_of_finrank_eq (by
      rintro v ⟨c, rfl⟩
      rw [← range_curlDisp3D_eq_volumetricKernel hn hh]
      exact ⟨gaugeInject3D n c, rfl⟩) ?_
  rw [LinearMap.finrank_range_of_inj hinj, finrank_volumetricKernel_three hn hh]
  simp only [finrank_prod, finrank_pi, Fintype.card_prod, Fintype.card_fin]; ring

/-! ### 4. Cotree Indexing, Matrix Representation, and Basis Curl Support Locality -/
/-- Canonical sum index type for 3D cotree edge degrees of freedom (`x`, `y`, `z` edges). -/
abbrev CotreeDof3D (n : ℕ) := (Fin (n - 1) × Fin (n - 1)) ⊕
  (Fin (n - 1) × Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin (n - 1) × Fin n)
/-- Canonical linear equivalence identifying `CotreeEdge3D n` with `CotreeDof3D n → ℝ`. -/
def cotreeEdge3DEquiv (n : ℕ) : CotreeEdge3D n ≃ₗ[ℝ] (CotreeDof3D n → ℝ) :=
  mkLinEquiv (fun c idx ↦ match idx with
      | .inl p => c.1 p | .inr (.inl p) => c.2.1 p | .inr (.inr p) => c.2.2 p)
    (fun v ↦ (fun p ↦ v (.inl p), fun p ↦ v (.inr (.inl p)), fun p ↦ v (.inr (.inr p))))
    (fun _ ↦ by ext ⟨_, _⟩ <;> rfl) (fun _ ↦ by ext (_ | _ | _) <;> rfl)
    (fun _ _ ↦ by ext (_ | _ | _) <;> rfl) (fun _ _ ↦ by ext (_ | _ | _) <;> rfl)
/-- Canonical basis vector in `CotreeEdge3D n` associated with `idx : CotreeDof3D n`. -/
def cotreeBasis (n : ℕ) (idx : CotreeDof3D n) : CotreeEdge3D n :=
  (cotreeEdge3DEquiv n).symm (Pi.single idx 1)
/-- Basis expansion of any element of `CotreeEdge3D n` in terms of `cotreeBasis`. -/
theorem cotreeBasis_sum_repr (n : ℕ) (c : CotreeEdge3D n) :
    ∑ idx : CotreeDof3D n, cotreeEdge3DEquiv n c idx • cotreeBasis n idx = c :=
  (cotreeEdge3DEquiv n).injective (by
    rw [map_sum]
    simp_rw [map_smul, cotreeBasis, LinearEquiv.apply_symm_apply]
    ext; simp [Pi.single_apply])
/-- Matrix representation of `kernelTransfer3D m k h` in canonical bases. -/
noncomputable def kernelTransferMat3D (m k : ℕ) (h : ℝ) :
    Matrix (Cell 3 (m * k) × Fin 3) (CotreeDof3D m) ℝ :=
  Matrix.of fun p idx ↦ kernelTransfer3D m k h (cotreeBasis m idx) p.1 p.2
/-- Matrix-vector action of `kernelTransferMat3D m k h`. -/
theorem kernelTransferMat3D_mulVec (m k : ℕ) (h : ℝ) (x : CotreeDof3D m → ℝ)
    (c : Cell 3 (m * k)) (d : Fin 3) :
    ((kernelTransferMat3D m k h) *ᵥ x) (c, d) =
      kernelTransfer3D m k h ((cotreeEdge3DEquiv m).symm x) c d := by
  have hr := cotreeBasis_sum_repr m ((cotreeEdge3DEquiv m).symm x)
  simp only [LinearEquiv.apply_symm_apply] at hr; conv_rhs => rw [← hr]
  simp only [mulVec, dotProduct, kernelTransferMat3D, Matrix.of_apply, map_sum, map_smul,
    Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma extendPotential2D_single_zero {n : ℕ} (a₀ b₀ : Fin (n - 1)) (x y : Fin (n + 1))
    (h : (x : ℕ) ≠ (a₀ : ℕ) + 1 ∨ (y : ℕ) ≠ (b₀ : ℕ) + 1) :
    extendPotential2D n (Pi.single (a₀, b₀) (1 : ℝ)) (x, y) = 0 :=
  extendPotential2D_eq _ (fun x' y' ↦ if (x' : ℕ) = a₀.val + 1 ∧ (y' : ℕ) = b₀.val + 1 then 1
    else 0) (fun _ ↦ by simp) (fun _ ↦ by dsimp; split_ifs with hp <;> [omega; rfl])
    (fun _ ↦ by simp) (fun _ ↦ by dsimp; split_ifs with hp <;> [omega; rfl])
    (fun i j ↦ by dsimp [Pi.single_apply]; by_cases hi : i = a₀ <;> by_cases hj : j = b₀ <;>
      simp [Prod.ext_iff, hi, hj, show (i : ℕ) = a₀.val ↔ i = a₀ from Fin.ext_iff.symm,
        show (j : ℕ) = b₀.val ↔ j = b₀ from Fin.ext_iff.symm]) x y |>.trans
    (ite_eq_right_iff.mpr fun hp ↦ by rcases h with h | h <;> exact absurd (by omega) h)
/-- Support locality of 2D nodal basis curls: each basis curl `K_h (Pi.single p 1)` vanishes
outside `incidentCells a` for the interior vertex `a = p + 1`. -/
theorem curlDisp2D_basis_support (n : ℕ) (h : ℝ) (p : Fin (n - 1) × Fin (n - 1)) :
    ∃ a : Vertex 2 n,
      ∀ c : Cell 2 n, c ∉ incidentCells a → curlDisp2D n h (Pi.single p 1) c = 0 := by
  refine ⟨![⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩], fun c hc ↦ ?_⟩
  rw [mem_incidentCells, incident_iff, Fin.forall_fin_two] at hc
  have hninc : ((c 0).val ≠ p.1.val + 1 ∧ (c 0).val + 1 ≠ p.1.val + 1) ∨
      ((c 1).val ≠ p.2.val + 1 ∧ (c 1).val + 1 ≠ p.2.val + 1) := by
    by_contra hcon; push Not at hcon; exact hc
      ⟨by by_cases h1 : (c 0).val = p.1.val + 1 <;> [exact .inl h1; exact .inr (hcon.1 h1)],
       by by_cases h2 : (c 1).val = p.2.val + 1 <;> [exact .inl h2; exact .inr (hcon.2 h2)]⟩
  have hz (x y : Fin (n + 1)) (hx : x = (c 0).castSucc ∨ x = (c 0).succ)
      (hy : y = (c 1).castSucc ∨ y = (c 1).succ) :
      extendPotential2D n (Pi.single p 1) (x, y) = 0 := by
    rcases hninc with ⟨_, _⟩ | ⟨_, _⟩
    · exact extendPotential2D_single_zero p.1 p.2 x y (.inl (by rcases hx with rfl | rfl <;>
        assumption))
    · exact extendPotential2D_single_zero p.1 p.2 x y (.inr (by rcases hy with rfl | rfl <;>
        assumption))
  ext d; rw [Pi.zero_apply]; fin_cases d
  · change curl2D n h (Pi.single p 1) ((c 0, c 1), 0) = 0
    simp [curl2D_apply_zero, hz _ _ (.inl rfl) (.inr rfl), hz _ _ (.inr rfl) (.inr rfl),
      hz _ _ (.inl rfl) (.inl rfl), hz _ _ (.inr rfl) (.inl rfl)]
  · change curl2D n h (Pi.single p 1) ((c 0, c 1), 1) = 0
    simp [curl2D_apply_one, hz _ _ (.inl rfl) (.inr rfl), hz _ _ (.inr rfl) (.inr rfl),
      hz _ _ (.inl rfl) (.inl rfl), hz _ _ (.inr rfl) (.inl rfl)]
private lemma sum_matA_matL_zero_of_plane {n : ℕ} (i j : Fin n) (a₀ b₀ : Fin (n - 1))
    (P : Prop) [Decidable P] (g : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hg : ∀ x y, g x y = extendPotential2D n (if P then Pi.single (a₀, b₀) 1 else 0) (x, y))
    (hdisj : ¬ P ∨ ¬ (i.val = (Fin.rev (⟨a₀.val + 1, by omega⟩ : Fin (n + 1))).val ∨
        i.val + 1 = (Fin.rev (⟨a₀.val + 1, by omega⟩ : Fin (n + 1))).val) ∨
      ¬ (j.val = (Fin.rev (⟨b₀.val + 1, by omega⟩ : Fin (n + 1))).val ∨
        j.val + 1 = (Fin.rev (⟨b₀.val + 1, by omega⟩ : Fin (n + 1))).val)) :
    (∑ x, ∑ y, matA n i x * matL n j y * g x y = 0) ∧
      (∑ x, ∑ y, matL n i x * matA n j y * g x y = 0) := by
  have hAL (k : Fin n) (x : Fin (n + 1)) (hne : ¬ (k.val = (Fin.rev x).val ∨ k.val + 1 =
      (Fin.rev x).val)) : matA n k x = 0 ∧ matL n k x = 0 :=
    ⟨by rw [matA_apply, matM_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero],
     by rw [matL_apply, matG_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd (.inr h) hne,
          ite_eq_right_iff.mpr fun h ↦ absurd (.inl h) hne]⟩
  have hz0 (x y) : extendPotential2D n 0 (x, y) = 0 := congrFun (map_zero _) _
  have ht (x y : Fin (n + 1)) :
      matA n i x * matL n j y * g x y = 0 ∧ matL n i x * matA n j y * g x y = 0 := by
    rw [hg]; rcases hdisj with hP | hqx | hqy
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP, hz0]; simp
    · by_cases hx : (x : ℕ) = a₀.val + 1
      · rcases hAL i x (by simpa [show x = ⟨a₀.val + 1, by omega⟩ from Fin.ext hx] using hqx)
          with ⟨hA, hL⟩; rw [hA, hL]; simp
      · split_ifs <;> simp [extendPotential2D_single_zero a₀ b₀ x y (.inl hx), hz0]
    · by_cases hy : (y : ℕ) = b₀.val + 1
      · rcases hAL j y (by simpa [show y = ⟨b₀.val + 1, by omega⟩ from Fin.ext hy] using hqy)
          with ⟨hA, hL⟩; rw [hA, hL]; simp
      · split_ifs <;> simp [extendPotential2D_single_zero a₀ b₀ x y (.inr hy), hz0]
  exact ⟨Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ (ht x y).1,
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ (ht x y).2⟩
private lemma sum_matA_matL_zero_of_zero {n : ℕ} {i j : Fin n} {g : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hg : ∀ x y, g x y = extendPotential2D n (0 : Potential2D n) (x, y)) :
    (∑ x, ∑ y, matA n i x * matL n j y * g x y = 0) ∧
      (∑ x, ∑ y, matL n i x * matA n j y * g x y = 0) := by
  have h0 (x y) : g x y = 0 := (hg x y).trans (congrFun (map_zero _) _)
  exact ⟨Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h0],
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h0]⟩
/-- Support locality of 3D cotree basis curls: each basis curl `K_h (G_h (cotreeBasis n idx))`
vanishes outside `incidentCells a` for a vertex `a`. -/
theorem curlDisp3D_cotreeBasis_support {n : ℕ} (_hn : 1 ≤ n) (h : ℝ) (idx : CotreeDof3D n) :
    ∃ a : Vertex 3 n, ∀ c : Cell 3 n, c ∉ incidentCells a →
      curlDisp3D n h (gaugeInject3D n (cotreeBasis n idx)) c = 0 := by
  have hc0 {e : Edge3D n} {c : Cell 3 n}
      (hx : (∑ x, ∑ y, matA n (c 1) x * matL n (c 2) y * extendEdgeX n e.1 (c 0) x y = 0) ∧
        (∑ x, ∑ y, matL n (c 1) x * matA n (c 2) y * extendEdgeX n e.1 (c 0) x y = 0))
      (hy : (∑ x, ∑ y, matA n (c 0) x * matL n (c 2) y * extendEdgeY n e.2.1 x (c 1) y = 0) ∧
        (∑ x, ∑ y, matL n (c 0) x * matA n (c 2) y * extendEdgeY n e.2.1 x (c 1) y = 0))
      (hz : (∑ x, ∑ y, matA n (c 0) x * matL n (c 1) y * extendEdgeZ n e.2.2 x y (c 2) = 0) ∧
        (∑ x, ∑ y, matL n (c 0) x * matA n (c 1) y * extendEdgeZ n e.2.2 x y (c 2) = 0)) :
      curlDisp3D n h e c = 0 := by
    ext d; rw [Pi.zero_apply]; fin_cases d
    · change curl3D n h e ((c 0, c 1, c 2), 0) = 0; rw [curl3D_apply_zero, hy.1, hz.1]; simp
    · change curl3D n h e ((c 0, c 1, c 2), 1) = 0; rw [curl3D_apply_one, hx.1, hz.2]; simp
    · change curl3D n h e ((c 0, c 1, c 2), 2) = 0; rw [curl3D_apply_two, hx.2, hy.2]; simp
  have hgx (c : Cell 3 n) (idx' :
      (Fin (n - 1) × Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin (n - 1) × Fin n)) :=
    sum_matA_matL_zero_of_zero (i := c 1) (j := c 2)
      (g := extendEdgeX n (gaugeInject3D n (cotreeBasis n (.inr idx'))).1 (c 0)) fun b' c' ↦
      congrFun (congrArg (extendPotential2D n) (funext fun _ ↦ by
        simp [gaugeInject3D, prod3Lin, mk1DLin, cotreeBasis, cotreeEdge3DEquiv])) (b', c')
  rcases idx with ⟨b₀, c₀⟩ | ⟨a₀, j₀, c₀⟩ | ⟨a₀, b₀, k₀⟩
  · refine ⟨![⟨n, Nat.lt_succ_self n⟩, Fin.rev ⟨b₀.val + 1, by omega⟩,
        Fin.rev ⟨c₀.val + 1, by omega⟩], fun c hc ↦ ?_⟩
    have ha0 : (![⟨n, Nat.lt_succ_self n⟩, Fin.rev ⟨b₀.val + 1, by omega⟩,
        Fin.rev ⟨c₀.val + 1, by omega⟩] : Vertex 3 n) 0 = ⟨n, Nat.lt_succ_self n⟩ := rfl
    have ha1 : (![⟨n, Nat.lt_succ_self n⟩, Fin.rev ⟨b₀.val + 1, by omega⟩,
        Fin.rev ⟨c₀.val + 1, by omega⟩] : Vertex 3 n) 1 = Fin.rev ⟨b₀.val + 1, by omega⟩ := rfl
    have ha2 : (![⟨n, Nat.lt_succ_self n⟩, Fin.rev ⟨b₀.val + 1, by omega⟩,
        Fin.rev ⟨c₀.val + 1, by omega⟩] : Vertex 3 n) 2 = Fin.rev ⟨c₀.val + 1, by omega⟩ := rfl
    rw [mem_incidentCells, incident_iff, forall_fin_three, ha0, ha1, ha2] at hc
    refine hc0 ?_ (sum_matA_matL_zero_of_zero fun a' c' ↦
        congrFun (congrArg (extendPotential2D n) (funext fun _ ↦ by
          simp [gaugeInject3D, prod3Lin, cotreeBasis, cotreeEdge3DEquiv])) (a', c'))
      (sum_matA_matL_zero_of_zero fun a' b' ↦
        congrFun (congrArg (extendPotential2D n) (funext fun _ ↦ by
          simp [gaugeInject3D, prod3Lin, cotreeBasis, cotreeEdge3DEquiv])) (a', b'))
    refine sum_matA_matL_zero_of_plane (c 1) (c 2) b₀ c₀ ((c 0).val = n - 1) _ (fun b' c' ↦
      congrFun (congrArg (extendPotential2D n) (funext fun _ ↦ by
        by_cases h0 : (c 0).val = n - 1 <;>
          simp [h0, gaugeInject3D, prod3Lin, mk1DLin, cotreeBasis, cotreeEdge3DEquiv,
            Pi.single_apply])) (b', c')) ?_
    by_contra hcon; push Not at hcon
    exact hc ⟨.inr (by have := (c 0).isLt; dsimp; omega), hcon.2.1, hcon.2.2⟩
  · refine ⟨![Fin.rev ⟨a₀.val + 1, by omega⟩, j₀.castSucc, Fin.rev ⟨c₀.val + 1, by omega⟩],
        fun c hc ↦ ?_⟩
    have ha0 : (![Fin.rev ⟨a₀.val + 1, by omega⟩, j₀.castSucc,
        Fin.rev ⟨c₀.val + 1, by omega⟩] : Vertex 3 n) 0 = Fin.rev ⟨a₀.val + 1, by omega⟩ := rfl
    have ha1 : (![Fin.rev ⟨a₀.val + 1, by omega⟩, j₀.castSucc,
        Fin.rev ⟨c₀.val + 1, by omega⟩] : Vertex 3 n) 1 = j₀.castSucc := rfl
    have ha2 : (![Fin.rev ⟨a₀.val + 1, by omega⟩, j₀.castSucc,
        Fin.rev ⟨c₀.val + 1, by omega⟩] : Vertex 3 n) 2 = Fin.rev ⟨c₀.val + 1, by omega⟩ := rfl
    rw [mem_incidentCells, incident_iff, forall_fin_three, ha0, ha1, ha2] at hc
    refine hc0 (hgx c (.inl (a₀, j₀, c₀))) ?_ (sum_matA_matL_zero_of_zero fun a' b' ↦
      congrFun (congrArg (extendPotential2D n) (funext fun _ ↦ by
        simp [gaugeInject3D, prod3Lin, cotreeBasis, cotreeEdge3DEquiv])) (a', b'))
    refine sum_matA_matL_zero_of_plane (c 0) (c 2) a₀ c₀ (c 1 = j₀) _ (fun a' c' ↦
      congrFun (congrArg (extendPotential2D n) (funext fun _ ↦ by
        by_cases hc1 : c 1 = j₀ <;>
          simp [hc1, gaugeInject3D, prod3Lin, cotreeBasis, cotreeEdge3DEquiv,
            Pi.single_apply, Prod.ext_iff])) (a', c')) ?_
    by_contra hcon; push Not at hcon
    exact hc ⟨hcon.2.1, .inl (congrArg Fin.val hcon.1), hcon.2.2⟩
  · refine ⟨![Fin.rev ⟨a₀.val + 1, by omega⟩, Fin.rev ⟨b₀.val + 1, by omega⟩, k₀.castSucc],
        fun c hc ↦ ?_⟩
    have ha0 : (![Fin.rev ⟨a₀.val + 1, by omega⟩, Fin.rev ⟨b₀.val + 1, by omega⟩,
        k₀.castSucc] : Vertex 3 n) 0 = Fin.rev ⟨a₀.val + 1, by omega⟩ := rfl
    have ha1 : (![Fin.rev ⟨a₀.val + 1, by omega⟩, Fin.rev ⟨b₀.val + 1, by omega⟩,
        k₀.castSucc] : Vertex 3 n) 1 = Fin.rev ⟨b₀.val + 1, by omega⟩ := rfl
    have ha2 : (![Fin.rev ⟨a₀.val + 1, by omega⟩, Fin.rev ⟨b₀.val + 1, by omega⟩,
        k₀.castSucc] : Vertex 3 n) 2 = k₀.castSucc := rfl
    rw [mem_incidentCells, incident_iff, forall_fin_three, ha0, ha1, ha2] at hc
    refine hc0 (hgx c (.inr (a₀, b₀, k₀))) (sum_matA_matL_zero_of_zero fun a' c' ↦
      congrFun (congrArg (extendPotential2D n) (funext fun _ ↦ by
        simp [gaugeInject3D, prod3Lin, cotreeBasis, cotreeEdge3DEquiv])) (a', c')) ?_
    refine sum_matA_matL_zero_of_plane (c 0) (c 1) a₀ b₀ (c 2 = k₀) _ (fun a' b' ↦
      congrFun (congrArg (extendPotential2D n) (funext fun _ ↦ by
        by_cases hc2 : c 2 = k₀ <;>
          simp [hc2, gaugeInject3D, prod3Lin, cotreeBasis, cotreeEdge3DEquiv,
            Pi.single_apply, Prod.ext_iff])) (a', b')) ?_
    by_contra hcon; push Not at hcon
    exact hc ⟨hcon.2.1, hcon.2.2, .inl (congrArg Fin.val hcon.1)⟩
end Papers.arxiv_2609_38871
