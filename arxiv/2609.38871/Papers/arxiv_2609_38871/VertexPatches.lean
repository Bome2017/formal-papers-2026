module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2609_38871.CartesianMesh

/-!
# Vertex Patches, Local Restrictions, and Finite Colorings (`arXiv:2609.38871`)

Formalization of the overlapping vertex-patch spaces, canonical displacement restriction operators,
concrete 2D and 3D patch enlargements, modulo-`k` vertex colorings with overlap-multiplicity
bounds, and damping-parameter admissibility from Shubin Fu and Xiang Zhong, *A Kernel-Aware Two-Grid
Preconditioner for Cell-Centered Nearly Incompressible Elasticity* (`arXiv:2609.38871`,
`nearly-2g-arxiv.tex`).

## Main declarations

* **Patch restriction matrices**: `patchRestrictMat`, `patchRestrictMat_def`,
  `patchRestrictMat_apply`, `patchRestrictMat_mulVec_apply`,
  `patchRestrictMat_transpose_mulVec_apply`, `patchRestrictMat_transpose_mulVec_injective`, and
  `localMat_mul_patchRestrictMat_transpose_eq_zero`.
* **Concrete patch cell sets**: `basicPatchCells`, `symm2DPatchCells`, `pos3DPatchCells`,
  `incidentCells_subset_symm2DPatchCells`, `card_symm2DPatchCells_le`,
  `symm2DPatchCells_nonempty`, `incidentCells_subset_pos3DPatchCells`,
  `card_pos3DPatchCells_le`, and `pos3DPatchCells_nonempty`.
* **Colorings and overlap counts**: `finTupleEquivPow`, `basicColor`, `symm2DColor`,
  `pos3DColor`, `card_basicColor_overlap_le`, `card_symm2DColor_overlap_le`, and
  `card_pos3DColor_overlap_le`.
* **Bundled colored patches and damping admissibility**: `ColoredVertexPatches`,
  `basicVertexPatches`, `symm2DVertexPatches`, `pos3DVertexPatches`,
  `symm2DVertexPatches_damping_admissible`, and `pos3DVertexPatches_damping_admissible`.

## Source correspondence

`nearly-2g-arxiv.tex` (`arXiv:2609.38871`):

* Section 3.3:
  `patchRestrictMat`, `patchRestrictMat_transpose_mulVec_apply`,
  `patchRestrictMat_transpose_mulVec_injective`, `localMat_mul_patchRestrictMat_transpose_eq_zero`,
  `basicPatchCells`, `symm2DPatchCells`, `pos3DPatchCells`.
* Section 4.4 (`\label{eq:color-upper-bound}`, lines 1781–1842):
  `finTupleEquivPow`, `basicColor`, `symm2DColor`, `pos3DColor`, `ColoredVertexPatches`,
  `basicVertexPatches`, `symm2DVertexPatches`, `pos3DVertexPatches`,
  `symm2DVertexPatches_damping_admissible`, `pos3DVertexPatches_damping_admissible`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2609_38871

/-! ### 1. Patch Restriction Operators -/

section PatchRestriction

/-- Canonical restriction matrix mapping global cell-centered displacements on `Cell d n × Fin d`
to the local patch displacement space `{ c : Cell d n // c ∈ cells } × Fin d`. -/
def patchRestrictMat {d n : ℕ} (cells : Finset (Cell d n)) :
    Matrix ({ c : Cell d n // c ∈ cells } × Fin d) (Cell d n × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.1.1 = q.1 ∧ p.2 = q.2 then 1 else 0

/-- Definitional expansion of `patchRestrictMat`. -/
theorem patchRestrictMat_def {d n : ℕ} (cells : Finset (Cell d n)) :
    patchRestrictMat cells =
      Matrix.of fun p q ↦ if p.1.1 = q.1 ∧ p.2 = q.2 then (1 : ℝ) else 0 := rfl

/-- Entry formula for `patchRestrictMat`. -/
@[simp, grind =]
theorem patchRestrictMat_apply {d n : ℕ} (cells : Finset (Cell d n))
    (p : { c : Cell d n // c ∈ cells } × Fin d) (q : Cell d n × Fin d) :
    patchRestrictMat cells p q = if p.1.1 = q.1 ∧ p.2 = q.2 then 1 else 0 := rfl

/-- Restriction of a global displacement vector onto a cell patch. -/
@[simp, grind =]
theorem patchRestrictMat_mulVec_apply {d n : ℕ} (cells : Finset (Cell d n))
    (v : Cell d n × Fin d → ℝ) (p : { c : Cell d n // c ∈ cells } × Fin d) :
    (patchRestrictMat cells *ᵥ v) p = v (p.1.1, p.2) := by
  simp only [Matrix.mulVec, dotProduct, patchRestrictMat_apply]
  rw [Finset.sum_eq_single (p.1.1, p.2)]
  · simp
  · intro q _ hq
    have hnot : ¬ (p.1.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦
      hq (Prod.ext h1.symm h2.symm)
    simp [hnot]
  · intro hm; exact absurd (Finset.mem_univ (p.1.1, p.2)) hm

/-- Zero-extension action of `(patchRestrictMat cells)ᵀ` on a local patch displacement vector. -/
@[simp, grind =]
theorem patchRestrictMat_transpose_mulVec_apply {d n : ℕ} (cells : Finset (Cell d n))
    (w : { c : Cell d n // c ∈ cells } × Fin d → ℝ) (q : Cell d n × Fin d) :
    ((patchRestrictMat cells)ᵀ *ᵥ w) q = if h : q.1 ∈ cells then w (⟨q.1, h⟩, q.2) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, patchRestrictMat_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨q.1, h⟩, q.2)]
    · simp
    · intro p _ hp
      have hnot : ¬ (p.1.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦
        hp (Prod.ext (Subtype.ext h1) h2)
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ ((⟨q.1, h⟩, q.2) :
        { c : Cell d n // c ∈ cells } × Fin d)) hm
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : p.1.1 ≠ q.1 := fun heq ↦ h (heq ▸ p.1.2)
    simp [hne]

/-- The prolongation map `(patchRestrictMat cells)ᵀ.mulVec` is injective. -/
theorem patchRestrictMat_transpose_mulVec_injective {d n : ℕ} (cells : Finset (Cell d n)) :
    Function.Injective (patchRestrictMat (d := d) (n := n) cells)ᵀ.mulVec := by
  intro w₁ w₂ hw
  ext ⟨⟨c, hc⟩, j⟩
  have hq := congrFun hw (c, j)
  simpa [patchRestrictMat_transpose_mulVec_apply, hc] using hq

/-- If all nonzero entries of `A_loc` have row and column cells in `S` and `S` is disjoint from
`cells`, then `A_loc * (patchRestrictMat cells)ᵀ = 0`. -/
theorem localMat_mul_patchRestrictMat_transpose_eq_zero {d n : ℕ}
    (A_loc : Matrix (Cell d n × Fin d) (Cell d n × Fin d) ℝ)
    (S cells : Finset (Cell d n))
    (hsupp : ∀ p q, A_loc p q ≠ 0 → p.1 ∈ S ∧ q.1 ∈ S)
    (hdisj : Disjoint S cells) :
    A_loc * (patchRestrictMat cells)ᵀ = 0 := by
  ext r p
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hA : A_loc r q = 0
  · simp [hA]
  · have hqS : q.1 ∈ S := (hsupp r q hA).2
    have hq_not_cells : q.1 ∉ cells := Finset.disjoint_left.mp hdisj hqS
    have hne : p.1.1 ≠ q.1 := fun heq ↦ hq_not_cells (heq ▸ p.1.2)
    simp [patchRestrictMat_apply, hne]

end PatchRestriction

/-! ### 2. Concrete Vertex Patch Cell Finsets -/

section ConcretePatches

private lemma incident_iff_int_bounds {d n : ℕ} (a : Vertex d n) (c : Cell d n) :
    Incident a c ↔
      ∀ j : Fin d, ((a j).val : ℤ) - 1 ≤ (c j).val ∧ ((c j).val : ℤ) ≤ (a j).val := by
  rw [incident_iff]
  refine forall_congr' fun j ↦ ?_
  omega

private lemma card_coord_interval_le {d n : ℕ} (a : Vertex d n) (lo hi : ℤ) (w : ℕ)
    (hw : 0 < w) (hlen : hi - lo < (w : ℤ)) :
    (Finset.univ.filter fun c : Cell d n ↦
      ∀ j : Fin d, (a j : ℤ) + lo ≤ (c j : ℤ) ∧ (c j : ℤ) ≤ (a j : ℤ) + hi).card ≤ w ^ d := by
  let enc : Cell d n → Fin d → Fin w := fun c j ↦
    ⟨((c j : ℤ) - (a j : ℤ) - lo).toNat % w, Nat.mod_lt _ hw⟩
  have hinj : Set.InjOn enc
      (Finset.univ.filter fun c : Cell d n ↦
        ∀ j : Fin d, (a j : ℤ) + lo ≤ (c j : ℤ) ∧ (c j : ℤ) ≤ (a j : ℤ) + hi :
          Set (Cell d n)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    funext j
    have hj := congrArg Fin.val (congrFun heq j)
    dsimp [enc] at hj
    have h₁ := hc₁ j
    have h₂ := hc₂ j
    have hmod₁ : ((c₁ j : ℤ) - (a j : ℤ) - lo).toNat < w := by omega
    have hmod₂ : ((c₂ j : ℤ) - (a j : ℤ) - lo).toNat < w := by omega
    rw [Nat.mod_eq_of_lt hmod₁, Nat.mod_eq_of_lt hmod₂] at hj
    exact Fin.ext (by omega)
  have hcard := Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using hcard

/-- Basic vertex patch consisting of the macro-cells incident to vertex `a`. -/
def basicPatchCells {d n : ℕ} (a : Vertex d n) : Finset (Cell d n) :=
  incidentCells a

/-- Definitional expansion of `basicPatchCells`. -/
theorem basicPatchCells_def {d n : ℕ} (a : Vertex d n) :
    basicPatchCells a = incidentCells a := rfl

/-- Membership characterization for `basicPatchCells`. -/
@[simp, grind =]
theorem mem_basicPatchCells {d n : ℕ} {a : Vertex d n} {c : Cell d n} :
    c ∈ basicPatchCells a ↔ Incident a c := by
  rw [basicPatchCells_def, mem_incidentCells]

/-- Symmetric one-layer enlarged 2D vertex patch containing all macro-cells with coordinates in
`[a j - 2, a j + 1]` in each direction. -/
def symm2DPatchCells {n : ℕ} (a : Vertex 2 n) : Finset (Cell 2 n) :=
  Finset.univ.filter fun c ↦
    ∀ j : Fin 2, ((a j).val : ℤ) - 2 ≤ (c j).val ∧ ((c j).val : ℤ) ≤ (a j).val + 1

/-- Definitional expansion of `symm2DPatchCells`. -/
theorem symm2DPatchCells_def {n : ℕ} (a : Vertex 2 n) :
    symm2DPatchCells a = Finset.univ.filter fun c ↦
      ∀ j : Fin 2, ((a j).val : ℤ) - 2 ≤ (c j).val ∧ ((c j).val : ℤ) ≤ (a j).val + 1 := rfl

/-- Membership characterization for `symm2DPatchCells`. -/
@[simp, grind =]
theorem mem_symm2DPatchCells {n : ℕ} {a : Vertex 2 n} {c : Cell 2 n} :
    c ∈ symm2DPatchCells a ↔
      ∀ j : Fin 2, ((a j).val : ℤ) - 2 ≤ (c j).val ∧ ((c j).val : ℤ) ≤ (a j).val + 1 := by
  simp [symm2DPatchCells_def]

/-- Every cell incident to vertex `a` lies in `symm2DPatchCells a`. -/
theorem incidentCells_subset_symm2DPatchCells {n : ℕ} (a : Vertex 2 n) :
    incidentCells a ⊆ symm2DPatchCells a := by
  intro c hc
  rw [mem_incidentCells, incident_iff_int_bounds] at hc
  rw [mem_symm2DPatchCells]
  intro j
  have hj := hc j
  omega

/-- Each symmetric 2D enlarged vertex patch contains at most `16` macro-cells. -/
theorem card_symm2DPatchCells_le {n : ℕ} (a : Vertex 2 n) :
    (symm2DPatchCells a).card ≤ 16 := by
  have h := card_coord_interval_le a (-2) 1 4 (by norm_num) (by norm_num)
  simpa [symm2DPatchCells_def, sub_eq_add_neg] using h

/-- Every symmetric 2D enlarged vertex patch is nonempty when `0 < n`. -/
theorem symm2DPatchCells_nonempty {n : ℕ} (hn : 0 < n) (a : Vertex 2 n) :
    (symm2DPatchCells a).Nonempty :=
  (incidentCells_nonempty hn a).mono (incidentCells_subset_symm2DPatchCells a)

/-- Positive-direction enlarged 3D vertex patch containing all macro-cells with coordinates in
`[a j - 1, a j + 1]` in each direction. -/
def pos3DPatchCells {n : ℕ} (a : Vertex 3 n) : Finset (Cell 3 n) :=
  Finset.univ.filter fun c ↦
    ∀ j : Fin 3, ((a j).val : ℤ) - 1 ≤ (c j).val ∧ ((c j).val : ℤ) ≤ (a j).val + 1

/-- Definitional expansion of `pos3DPatchCells`. -/
theorem pos3DPatchCells_def {n : ℕ} (a : Vertex 3 n) :
    pos3DPatchCells a = Finset.univ.filter fun c ↦
      ∀ j : Fin 3, ((a j).val : ℤ) - 1 ≤ (c j).val ∧ ((c j).val : ℤ) ≤ (a j).val + 1 := rfl

/-- Membership characterization for `pos3DPatchCells`. -/
@[simp, grind =]
theorem mem_pos3DPatchCells {n : ℕ} {a : Vertex 3 n} {c : Cell 3 n} :
    c ∈ pos3DPatchCells a ↔
      ∀ j : Fin 3, ((a j).val : ℤ) - 1 ≤ (c j).val ∧ ((c j).val : ℤ) ≤ (a j).val + 1 := by
  simp [pos3DPatchCells_def]

/-- Every cell incident to vertex `a` lies in `pos3DPatchCells a`. -/
theorem incidentCells_subset_pos3DPatchCells {n : ℕ} (a : Vertex 3 n) :
    incidentCells a ⊆ pos3DPatchCells a := by
  intro c hc
  rw [mem_incidentCells, incident_iff_int_bounds] at hc
  rw [mem_pos3DPatchCells]
  intro j
  have hj := hc j
  omega

/-- Each positive-direction 3D enlarged vertex patch contains at most `27` macro-cells. -/
theorem card_pos3DPatchCells_le {n : ℕ} (a : Vertex 3 n) :
    (pos3DPatchCells a).card ≤ 27 := by
  have h := card_coord_interval_le a (-1) 1 3 (by norm_num) (by norm_num)
  simpa [pos3DPatchCells_def, sub_eq_add_neg] using h

/-- Every positive-direction 3D enlarged vertex patch is nonempty when `0 < n`. -/
theorem pos3DPatchCells_nonempty {n : ℕ} (hn : 0 < n) (a : Vertex 3 n) :
    (pos3DPatchCells a).Nonempty :=
  (incidentCells_nonempty hn a).mono (incidentCells_subset_pos3DPatchCells a)

end ConcretePatches

/-! ### 3. Vertex Colorings and Overlap Multiplicity Bounds -/

section Colorings

/-- Explicit base-`k` equivalence `(Fin d → Fin k) ≃ Fin (k ^ d)` for `0 < k`. -/
def finTupleEquivPow (k : ℕ) (d : ℕ) (hk : 0 < k) : (Fin d → Fin k) ≃ Fin (k ^ d) :=
  match d with
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun f ↦ funext fun j ↦ Fin.elim0 j
      right_inv := fun x ↦ by
        dsimp only
        apply Fin.ext
        dsimp only
        have hx := x.isLt
        simp only [pow_zero] at hx
        omega }
  | d + 1 =>
    let ih := finTupleEquivPow k d hk
    { toFun := fun f ↦
        ⟨(f 0).val + k * (ih (Fin.tail f)).val, by
          rw [pow_succ']
          have h0 := (f 0).isLt
          have h1 := (ih (Fin.tail f)).isLt
          nlinarith⟩
      invFun := fun m ↦
        Fin.cons ⟨m.val % k, Nat.mod_lt m.val hk⟩
          (ih.symm ⟨m.val / k, by
            have hm : m.val < k * k ^ d := by simpa only [pow_succ'] using m.isLt
            exact Nat.div_lt_of_lt_mul hm⟩)
      left_inv := fun f ↦ by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero]
          apply Fin.ext
          dsimp only
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
        · intro j'
          simp only [Fin.cons_succ]
          have hdiv : ((f 0).val + k * (ih (Fin.tail f)).val) / k = (ih (Fin.tail f)).val := by
            rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (f 0).isLt, zero_add]
          rw [show (⟨((f 0).val + k * (ih (Fin.tail f)).val) / k, _⟩ : Fin (k ^ d)) =
              ih (Fin.tail f) from Fin.ext hdiv, ih.symm_apply_apply]
          rfl
      right_inv := fun m ↦ by
        apply Fin.ext
        change m.val % k + k * (ih (ih.symm ⟨m.val / k, _⟩)).val = m.val
        rw [ih.apply_symm_apply]
        exact Nat.mod_add_div m.val k }

private lemma eq_of_mod_eq_of_Icc {x y : ℕ} {L U : ℤ} {m : ℕ}
    (hmod : x % m = y % m) (hx : L ≤ (x : ℤ) ∧ (x : ℤ) ≤ U) (hy : L ≤ (y : ℤ) ∧ (y : ℤ) ≤ U)
    (hlen : U - L < (m : ℤ)) : x = y := by
  have hdiv : ((m : ℤ) ∣ (x : ℤ) - y) := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact_mod_cast hmod
  rcases hdiv with ⟨q, hq⟩
  have hzero : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : q ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q := by omega
      nlinarith
  rw [hzero, mul_zero] at hq
  omega

/-- Modulo-`3` per-coordinate vertex coloring for basic `2^d` vertex patches. -/
def basicColor {d n : ℕ} (a : Vertex d n) : Fin (3 ^ d) :=
  finTupleEquivPow 3 d (by norm_num) fun j ↦ ⟨(a j).val % 3, Nat.mod_lt _ (by norm_num)⟩

/-- Definitional expansion of `basicColor`. -/
theorem basicColor_def {d n : ℕ} (a : Vertex d n) :
    basicColor a =
      finTupleEquivPow 3 d (by norm_num) fun j ↦ ⟨(a j).val % 3, Nat.mod_lt _ (by norm_num)⟩ :=
  rfl

/-- Characterization of equality under `basicColor`. -/
theorem basicColor_eq_iff {d n : ℕ} (a₁ a₂ : Vertex d n) :
    basicColor a₁ = basicColor a₂ ↔ ∀ j : Fin d, (a₁ j).val % 3 = (a₂ j).val % 3 := by
  rw [basicColor_def, basicColor_def, (finTupleEquivPow 3 d (by norm_num)).apply_eq_iff_eq,
    funext_iff]
  exact forall_congr' fun j ↦ Fin.ext_iff

/-- Every interaction region `incidentCells b` overlaps at most one basic vertex patch of a given
modulo-`3` color. -/
theorem card_basicColor_overlap_le {d n : ℕ} (j : Fin (3 ^ d)) (b : Vertex d n) :
    Nat.card { i : Vertex d n // basicColor i = j ∧
      (incidentCells b ∩ basicPatchCells i).Nonempty } ≤ 1 := by
  refine Finite.card_le_one_iff_subsingleton.mpr ⟨?_⟩
  rintro ⟨i₁, hcol₁, c₁, hc₁⟩ ⟨i₂, hcol₂, c₂, hc₂⟩
  rw [Finset.mem_inter, mem_incidentCells, incident_iff_int_bounds, mem_basicPatchCells,
    incident_iff_int_bounds] at hc₁ hc₂
  have hmod := (basicColor_eq_iff i₁ i₂).mp (hcol₁.trans hcol₂.symm)
  have hi : ∀ k : Fin d, (i₁ k).val = (i₂ k).val := fun k ↦ by
    have hk₁b := hc₁.1 k
    have hk₁i := hc₁.2 k
    have hk₂b := hc₂.1 k
    have hk₂i := hc₂.2 k
    exact eq_of_mod_eq_of_Icc (hmod k)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by norm_num : ((b k).val : ℤ) + 1 -
        (((b k).val : ℤ) - 1) < (3 : ℤ))
  exact Subtype.ext (funext fun k ↦ Fin.ext (hi k))

/-- Modulo-`5` per-coordinate vertex coloring for symmetric 2D enlarged vertex patches. -/
def symm2DColor {n : ℕ} (a : Vertex 2 n) : Fin 25 :=
  Fin.cast (by norm_num) <|
    finTupleEquivPow 5 2 (by norm_num) fun j ↦ ⟨(a j).val % 5, Nat.mod_lt _ (by norm_num)⟩

/-- Definitional expansion of `symm2DColor`. -/
theorem symm2DColor_def {n : ℕ} (a : Vertex 2 n) :
    symm2DColor a = Fin.cast (by norm_num)
      (finTupleEquivPow 5 2 (by norm_num) fun j ↦ ⟨(a j).val % 5, Nat.mod_lt _ (by norm_num)⟩) :=
  rfl

/-- Characterization of equality under `symm2DColor`. -/
theorem symm2DColor_eq_iff {n : ℕ} (a₁ a₂ : Vertex 2 n) :
    symm2DColor a₁ = symm2DColor a₂ ↔ ∀ j : Fin 2, (a₁ j).val % 5 = (a₂ j).val % 5 := by
  rw [symm2DColor_def, symm2DColor_def, Fin.cast_inj,
    (finTupleEquivPow 5 2 (by norm_num)).apply_eq_iff_eq, funext_iff]
  exact forall_congr' fun j ↦ Fin.ext_iff

/-- Every 2D interaction region `incidentCells b` overlaps at most one symmetric enlarged vertex
patch of a given modulo-`5` color. -/
theorem card_symm2DColor_overlap_le {n : ℕ} (j : Fin 25) (b : Vertex 2 n) :
    Nat.card { i : Vertex 2 n // symm2DColor i = j ∧
      (incidentCells b ∩ symm2DPatchCells i).Nonempty } ≤ 1 := by
  refine Finite.card_le_one_iff_subsingleton.mpr ⟨?_⟩
  rintro ⟨i₁, hcol₁, c₁, hc₁⟩ ⟨i₂, hcol₂, c₂, hc₂⟩
  rw [Finset.mem_inter, mem_incidentCells, incident_iff_int_bounds, mem_symm2DPatchCells] at hc₁ hc₂
  have hmod := (symm2DColor_eq_iff i₁ i₂).mp (hcol₁.trans hcol₂.symm)
  have hi : ∀ k : Fin 2, (i₁ k).val = (i₂ k).val := fun k ↦ by
    have hk₁b := hc₁.1 k
    have hk₁i := hc₁.2 k
    have hk₂b := hc₂.1 k
    have hk₂i := hc₂.2 k
    exact eq_of_mod_eq_of_Icc (hmod k)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by norm_num : ((b k).val : ℤ) + 2 -
        (((b k).val : ℤ) - 2) < (5 : ℤ))
  exact Subtype.ext (funext fun k ↦ Fin.ext (hi k))

/-- Modulo-`3` per-coordinate vertex coloring for positive-direction 3D enlarged vertex patches. -/
def pos3DColor {n : ℕ} (a : Vertex 3 n) : Fin 27 :=
  Fin.cast (by norm_num) (basicColor a)

/-- Definitional expansion of `pos3DColor`. -/
theorem pos3DColor_def {n : ℕ} (a : Vertex 3 n) :
    pos3DColor a = Fin.cast (by norm_num) (basicColor a) := rfl

/-- Characterization of equality under `pos3DColor`. -/
theorem pos3DColor_eq_iff {n : ℕ} (a₁ a₂ : Vertex 3 n) :
    pos3DColor a₁ = pos3DColor a₂ ↔ ∀ j : Fin 3, (a₁ j).val % 3 = (a₂ j).val % 3 := by
  rw [pos3DColor_def, pos3DColor_def, Fin.cast_inj, basicColor_eq_iff]

/-- Every 3D interaction region `incidentCells b` overlaps at most `8` positive-direction enlarged
vertex patches of a given modulo-`3` color. -/
theorem card_pos3DColor_overlap_le {n : ℕ} (j : Fin 27) (b : Vertex 3 n) :
    Nat.card { i : Vertex 3 n // pos3DColor i = j ∧
      (incidentCells b ∩ pos3DPatchCells i).Nonempty } ≤ 8 := by
  let enc : { i : Vertex 3 n // pos3DColor i = j ∧
      (incidentCells b ∩ pos3DPatchCells i).Nonempty } → Fin 3 → Bool :=
    fun ⟨i, _⟩ k ↦ decide ((i k).val = (b k).val + 1)
  have hinj : Function.Injective enc := by
    rintro ⟨i₁, hcol₁, c₁, hc₁⟩ ⟨i₂, hcol₂, c₂, hc₂⟩ heq
    rw [Finset.mem_inter, mem_incidentCells, incident_iff_int_bounds, mem_pos3DPatchCells]
      at hc₁ hc₂
    have hmod := (pos3DColor_eq_iff i₁ i₂).mp (hcol₁.trans hcol₂.symm)
    have hi : ∀ k : Fin 3, (i₁ k).val = (i₂ k).val := fun k ↦ by
      have hbit : decide ((i₁ k).val = (b k).val + 1) = decide ((i₂ k).val = (b k).val + 1) :=
        congrFun heq k
      have hk₁b := hc₁.1 k
      have hk₁i := hc₁.2 k
      have hk₂b := hc₂.1 k
      have hk₂i := hc₂.2 k
      by_cases htop : (i₁ k).val = (b k).val + 1
      · have htop₂ : (i₂ k).val = (b k).val + 1 := of_decide_eq_true (hbit ▸ decide_eq_true htop)
        exact htop.trans htop₂.symm
      · have htop₂ : (i₂ k).val ≠ (b k).val + 1 := of_decide_eq_false (hbit ▸ decide_eq_false htop)
        exact eq_of_mod_eq_of_Icc (hmod k)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by norm_num : ((b k).val : ℤ) -
            (((b k).val : ℤ) - 2) < (3 : ℤ))
    exact Subtype.ext (funext fun k ↦ Fin.ext (hi k))
  calc Nat.card { i : Vertex 3 n // pos3DColor i = j ∧
          (incidentCells b ∩ pos3DPatchCells i).Nonempty }
      ≤ Nat.card (Fin 3 → Bool) := Nat.card_le_card_of_injective enc hinj
    _ = 8 := by simp

end Colorings

/-! ### 4. Bundled Colored Vertex Patches and Damping Admissibility -/

section BundledPatches

/-- Collection of enlarged vertex patches equipped with a finite vertex coloring and uniform
colorwise interaction-region overlap multiplicity bound. -/
@[ext]
structure ColoredVertexPatches (d n : ℕ) where
  /-- Finset of macro-cells forming the patch around each vertex `a`. -/
  patchCells : Vertex d n → Finset (Cell d n)
  /-- Each patch contains the basic interaction-region cells incident to `a`. -/
  enlarges : ∀ a, incidentCells a ⊆ patchCells a
  /-- Number of color classes. -/
  Nc : ℕ
  /-- The number of color classes is positive. -/
  hnC : 0 < Nc
  /-- Assignment of a color class in `Fin Nc` to each vertex. -/
  color : Vertex d n → Fin Nc
  /-- Overlap-multiplicity constant `cCol`. -/
  cCol : ℝ
  /-- Positivity of the overlap-multiplicity constant `cCol`. -/
  hC_pos : 0 < cCol
  /-- Colorwise overlap bound: every interaction region `incidentCells b` meets at most `cCol`
  patches of each color `j`. -/
  hcol : ∀ j b,
    ((Nat.card { i : Vertex d n // color i = j ∧ (incidentCells b ∩ patchCells i).Nonempty } :
      ℕ) : ℝ) ≤ cCol

/-- Every patch in a `ColoredVertexPatches` family is nonempty when `0 < n`. -/
theorem ColoredVertexPatches.nonempty {d n : ℕ} (P : ColoredVertexPatches d n) (hn : 0 < n)
    (a : Vertex d n) : (P.patchCells a).Nonempty :=
  (incidentCells_nonempty hn a).mono (P.enlarges a)

/-- Basic `2^d` vertex patches with `3^d`-coloring and overlap constant `cCol = 1`. -/
def basicVertexPatches (d n : ℕ) : ColoredVertexPatches d n where
  patchCells := basicPatchCells
  enlarges _ := Finset.Subset.rfl
  Nc := 3 ^ d
  hnC := pow_pos (by norm_num) d
  color := basicColor
  cCol := 1
  hC_pos := zero_lt_one
  hcol j b := by exact_mod_cast card_basicColor_overlap_le j b

/-- Patch-cell map of `basicVertexPatches`. -/
@[simp]
theorem basicVertexPatches_patchCells (d n : ℕ) :
    (basicVertexPatches d n).patchCells = basicPatchCells := rfl

/-- Number of colors of `basicVertexPatches`. -/
@[simp]
theorem basicVertexPatches_Nc (d n : ℕ) : (basicVertexPatches d n).Nc = 3 ^ d := rfl

/-- Color assignment of `basicVertexPatches`. -/
@[simp]
theorem basicVertexPatches_color (d n : ℕ) : (basicVertexPatches d n).color = basicColor := rfl

/-- Overlap constant of `basicVertexPatches`. -/
@[simp]
theorem basicVertexPatches_cCol (d n : ℕ) : (basicVertexPatches d n).cCol = 1 := rfl

/-- Symmetric one-layer enlarged 2D vertex patches with `25`-coloring and `cCol = 1`. -/
def symm2DVertexPatches (n : ℕ) : ColoredVertexPatches 2 n where
  patchCells := symm2DPatchCells
  enlarges := incidentCells_subset_symm2DPatchCells
  Nc := 25
  hnC := by norm_num
  color := symm2DColor
  cCol := 1
  hC_pos := zero_lt_one
  hcol j b := by exact_mod_cast card_symm2DColor_overlap_le j b

/-- Patch-cell map of `symm2DVertexPatches`. -/
@[simp]
theorem symm2DVertexPatches_patchCells (n : ℕ) :
    (symm2DVertexPatches n).patchCells = symm2DPatchCells := rfl

/-- Number of colors of `symm2DVertexPatches`. -/
@[simp]
theorem symm2DVertexPatches_Nc (n : ℕ) : (symm2DVertexPatches n).Nc = 25 := rfl

/-- Color assignment of `symm2DVertexPatches`. -/
@[simp]
theorem symm2DVertexPatches_color (n : ℕ) : (symm2DVertexPatches n).color = symm2DColor := rfl

/-- Overlap constant of `symm2DVertexPatches`. -/
@[simp]
theorem symm2DVertexPatches_cCol (n : ℕ) : (symm2DVertexPatches n).cCol = 1 := rfl

/-- Positive-direction enlarged 3D vertex patches with `27`-coloring and `cCol = 8`. -/
def pos3DVertexPatches (n : ℕ) : ColoredVertexPatches 3 n where
  patchCells := pos3DPatchCells
  enlarges := incidentCells_subset_pos3DPatchCells
  Nc := 27
  hnC := by norm_num
  color := pos3DColor
  cCol := 8
  hC_pos := by norm_num
  hcol j b := by exact_mod_cast card_pos3DColor_overlap_le j b

/-- Patch-cell map of `pos3DVertexPatches`. -/
@[simp]
theorem pos3DVertexPatches_patchCells (n : ℕ) :
    (pos3DVertexPatches n).patchCells = pos3DPatchCells := rfl

/-- Number of colors of `pos3DVertexPatches`. -/
@[simp]
theorem pos3DVertexPatches_Nc (n : ℕ) : (pos3DVertexPatches n).Nc = 27 := rfl

/-- Color assignment of `pos3DVertexPatches`. -/
@[simp]
theorem pos3DVertexPatches_color (n : ℕ) : (pos3DVertexPatches n).color = pos3DColor := rfl

/-- Overlap constant of `pos3DVertexPatches`. -/
@[simp]
theorem pos3DVertexPatches_cCol (n : ℕ) : (pos3DVertexPatches n).cCol = 8 := rfl

/-- Damping parameter `ω_s = 1` satisfies the stability bound `ω_s * cCol < 2` for the symmetric
2D vertex-patch coloring. -/
theorem symm2DVertexPatches_damping_admissible (n : ℕ) :
    (1 : ℝ) * (symm2DVertexPatches n).cCol < 2 := by
  rw [symm2DVertexPatches_cCol]
  norm_num

/-- Damping parameter `ω_s = 0.24` satisfies the stability bound `ω_s * cCol < 2` for the
positive-direction 3D vertex-patch coloring. -/
theorem pos3DVertexPatches_damping_admissible (n : ℕ) :
    (0.24 : ℝ) * (pos3DVertexPatches n).cCol < 2 := by
  rw [pos3DVertexPatches_cCol]
  norm_num

end BundledPatches

end Papers.arxiv_2609_38871
