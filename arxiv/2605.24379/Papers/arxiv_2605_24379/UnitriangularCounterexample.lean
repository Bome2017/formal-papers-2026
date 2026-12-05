module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyun Ding, Xu Wang, "On the complexity
   of extensions of non-archimedean Polish groups admitting a compatible complete left-invariant
   metric", arXiv:2605.24379, https://arxiv.org/abs/2605.24379. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24379.RowFiniteEndomorphisms
public import Papers.arxiv_2605_24379.BalancedEquivalence

/-!
# $4 \times 4$ Unitriangular Proper $3$-CLI Abelian-by-Abelian Counterexample

This module formalizes Section 7, Theorem 5.3 / Theorem 1.3, and Errata #2 of
`arXiv:2605.24379v1` in Lean with standard Lean axioms:

1. **`Unitriangular4` ($U$), open basis $(U_n)$, and Proposition 7.3**: Polish non-archimedean
   group $U$ and `IsDGNB unitriangularOpenSubgroup`.
2. **Coset invariants $N_1, N_2, N_3$ and Lemma 7.4 (1)–(4)**: coset invariance, stabilizer
   characterization, and $U_{N_2(X)}$ / $U_n$ invariance.
3. **Orbit-tree ranks and proper $3$-CLI proof (Lemmas 7.5 and 7.6)**: node ranks on
   $T_{\mathcal{U}}^{U / U_n}$, $\rho(T_{\mathcal{U}}^{U / U_n}) = \omega \cdot 2 + n$ for
   $n \ge 1$, $\rho(\mathcal{U}) = \omega \cdot 3$, `IsCLIGroup Unitriangular4`, and
   `IsProperAlphaCLI Unitriangular4 3`.
4. **Theorem 5.3 / 1.3 and refutations**: repaired subgroup `unitriangularNormalSubgroup`
   ($d \in L$, $e, f \in \mathbb{Z}^\omega$) with $N$ and $U / N$ abelian $1$-CLI, refuting
   `DingWangProblem.{0}`, `AllisonPanagiotopoulosProblem.{0}`, and `cliRank` subadditivity.
5. **Errata #2**: `diagEndZOmega : (ℕ → ℤ) →+ L` and `unitriangularDiagNormalSubgroup` ($d \in G$)
   showing `U ⧸ unitriangularDiagNormalSubgroup` is non-abelian.

## Main declarations

- `Papers.arxiv_2605_24379.Unitriangular4`,
  `Papers.arxiv_2605_24379.unitriangularOpenSubgroup`,
  `Papers.arxiv_2605_24379.isDGNB_unitriangularOpenSubgroup`.
- `Papers.arxiv_2605_24379.unitriangularN1`, `Papers.arxiv_2605_24379.unitriangularN2`,
  `Papers.arxiv_2605_24379.unitriangularN3`,
  `Papers.arxiv_2605_24379.unitriangularN_eq_of_mk_eq`,
  `Papers.arxiv_2605_24379.unitriangularN3_le_iff_forall_smul_mk_eq`.
- `Papers.arxiv_2605_24379.treeRank_unitriangularQuotient_eq`,
  `Papers.arxiv_2605_24379.dgnbRank_unitriangularOpenSubgroup`,
  `Papers.arxiv_2605_24379.isProperAlphaCLI_unitriangular4`.
- `Papers.arxiv_2605_24379.unitriangularNormalSubgroup`,
  `Papers.arxiv_2605_24379.exists_proper_three_cli_abelian_extension`,
  `Papers.arxiv_2605_24379.not_dingWangProblem`,
  `Papers.arxiv_2605_24379.not_allisonPanagiotopoulosProblem`,
  `Papers.arxiv_2605_24379.not_cliRank_subadditive_unitriangular4`.
- `Papers.arxiv_2605_24379.diagEndZOmega`,
  `Papers.arxiv_2605_24379.unitriangularDiagNormalSubgroup`,
  `Papers.arxiv_2605_24379.exists_noncomm_quotient_unitriangularDiagNormalSubgroup`.

## Source correspondence

- `manuV1.tex`, Section 5 (lines 1135–1143) and Section 7
  (lines 1560–2033): $U$, Proposition 7.3, Lemmas 7.4–7.6, and Theorem 5.3 / 1.3.

## Formalization Notes

Line 2030 of `manuV1.tex` prints $d, e, f \in G$ rather than $d \in L$ and $e, f \in G$. Under
`diagEndZOmega`, `unitriangularDiagNormalSubgroup` is closed, normal, and abelian, yet its
quotient is non-abelian (`exists_noncomm_quotient_unitriangularDiagNormalSubgroup`). Theorem 5.3
/ 1.3 holds for `unitriangularNormalSubgroup` ($d \in L$, $e, f \in G$).
-/

public section

namespace Papers.arxiv_2605_24379

open Cardinal Filter Function Order Ordinal Set Topology

/-! ### 1. The Group `Unitriangular4` ($U$), Open Basis $(U_n)$, and Proposition 7.3 -/

section GroupAndTopology

/-- Elements of the $4 \times 4$ upper unitriangular group $U$ represented by their six entries:
`u, v, x : TopologicalAddEndZOmega` (positions $(1,2), (2,3), (1,3)$) and
`w, y, z : ℕ → ℤ` (positions $(3,4), (2,4), (1,4)$). -/
@[ext]
structure Unitriangular4 where
  /-- Superdiagonal entry $(1, 2) \in L$. -/
  u : TopologicalAddEndZOmega
  /-- Superdiagonal entry $(2, 3) \in L$. -/
  v : TopologicalAddEndZOmega
  /-- Superdiagonal entry $(3, 4) \in \mathbb{Z}^\omega$. -/
  w : ℕ → ℤ
  /-- Upper entry $(1, 3) \in L$. -/
  x : TopologicalAddEndZOmega
  /-- Upper entry $(2, 4) \in \mathbb{Z}^\omega$. -/
  y : ℕ → ℤ
  /-- Top-right entry $(1, 4) \in \mathbb{Z}^\omega$. -/
  z : ℕ → ℤ

/-- Identity element of `Unitriangular4`. -/
instance instOneUnitriangular4 : One Unitriangular4 := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

@[simp] theorem Unitriangular4.one_u : (1 : Unitriangular4).u = 0 := by rfl
@[simp] theorem Unitriangular4.one_v : (1 : Unitriangular4).v = 0 := by rfl
@[simp] theorem Unitriangular4.one_w : (1 : Unitriangular4).w = 0 := by rfl
@[simp] theorem Unitriangular4.one_x : (1 : Unitriangular4).x = 0 := by rfl
@[simp] theorem Unitriangular4.one_y : (1 : Unitriangular4).y = 0 := by rfl
@[simp] theorem Unitriangular4.one_z : (1 : Unitriangular4).z = 0 := by rfl

/-- Upper unitriangular matrix multiplication on `Unitriangular4`. -/
instance instMulUnitriangular4 : Mul Unitriangular4 where
  mul A X :=
    { u := A.u + X.u, v := A.v + X.v, w := A.w + X.w
      x := A.u * X.v + A.x + X.x, y := A.v X.w + A.y + X.y
      z := A.u X.y + A.x X.w + A.z + X.z }

@[simp] theorem Unitriangular4.mul_u (A X : Unitriangular4) : (A * X).u = A.u + X.u := by rfl
@[simp] theorem Unitriangular4.mul_v (A X : Unitriangular4) : (A * X).v = A.v + X.v := by rfl
@[simp] theorem Unitriangular4.mul_w (A X : Unitriangular4) : (A * X).w = A.w + X.w := by rfl
@[simp] theorem Unitriangular4.mul_x (A X : Unitriangular4) :
    (A * X).x = A.u * X.v + A.x + X.x := by rfl
@[simp] theorem Unitriangular4.mul_y (A X : Unitriangular4) :
    (A * X).y = A.v X.w + A.y + X.y := by rfl
@[simp] theorem Unitriangular4.mul_z (A X : Unitriangular4) :
    (A * X).z = A.u X.y + A.x X.w + A.z + X.z := by rfl

/-- Upper unitriangular matrix inverse on `Unitriangular4`. -/
instance instInvUnitriangular4 : Inv Unitriangular4 where
  inv X :=
    { u := -X.u, v := -X.v, w := -X.w, x := X.u * X.v - X.x, y := X.v X.w - X.y
      z := -(X.u (X.v X.w)) + X.u X.y + X.x X.w - X.z }

@[simp] theorem Unitriangular4.inv_u (X : Unitriangular4) : X⁻¹.u = -X.u := by rfl
@[simp] theorem Unitriangular4.inv_v (X : Unitriangular4) : X⁻¹.v = -X.v := by rfl
@[simp] theorem Unitriangular4.inv_w (X : Unitriangular4) : X⁻¹.w = -X.w := by rfl
@[simp] theorem Unitriangular4.inv_x (X : Unitriangular4) : X⁻¹.x = X.u * X.v - X.x := by rfl
@[simp] theorem Unitriangular4.inv_y (X : Unitriangular4) : X⁻¹.y = X.v X.w - X.y := by rfl
@[simp] theorem Unitriangular4.inv_z (X : Unitriangular4) :
    X⁻¹.z = -(X.u (X.v X.w)) + X.u X.y + X.x X.w - X.z := by rfl

/-- Group structure on `Unitriangular4`. -/
instance instGroupUnitriangular4 : Group Unitriangular4 where
  mul_assoc A B C := by
    ext : 1 <;> simp only [Unitriangular4.mul_u, Unitriangular4.mul_v, Unitriangular4.mul_w,
      Unitriangular4.mul_x, Unitriangular4.mul_y, Unitriangular4.mul_z,
      TopologicalAddEndZOmega.add_apply, TopologicalAddEndZOmega.mul_apply, map_add]
    all_goals first | exact add_assoc _ _ _ | noncomm_ring | abel
  one_mul X := by ext : 1 <;> simp
  mul_one X := by ext : 1 <;> simp
  inv_mul_cancel X := by
    ext : 1 <;> simp only [Unitriangular4.mul_u, Unitriangular4.mul_v, Unitriangular4.mul_w,
      Unitriangular4.mul_x, Unitriangular4.mul_y, Unitriangular4.mul_z, Unitriangular4.inv_u,
      Unitriangular4.inv_v, Unitriangular4.inv_w, Unitriangular4.inv_x, Unitriangular4.inv_y,
      Unitriangular4.inv_z, Unitriangular4.one_u, Unitriangular4.one_v, Unitriangular4.one_w,
      Unitriangular4.one_x, Unitriangular4.one_y, Unitriangular4.one_z]
    all_goals try exact neg_add_cancel _
    · noncomm_ring
    · simp only [TopologicalAddEndZOmega.neg_apply]; abel
    · simp only [TopologicalAddEndZOmega.neg_apply, TopologicalAddEndZOmega.sub_apply,
        TopologicalAddEndZOmega.mul_apply]; abel

/-- Coordinate $(1, 2)$ of `X₂⁻¹ * X₁`. -/
theorem Unitriangular4.inv_mul_u (X₁ X₂ : Unitriangular4) :
    (X₂⁻¹ * X₁).u = X₁.u - X₂.u := by simp [sub_eq_add_neg, add_comm]
/-- Coordinate $(2, 3)$ of `X₂⁻¹ * X₁`. -/
theorem Unitriangular4.inv_mul_v (X₁ X₂ : Unitriangular4) :
    (X₂⁻¹ * X₁).v = X₁.v - X₂.v := by simp [sub_eq_add_neg, add_comm]
/-- Coordinate $(3, 4)$ of `X₂⁻¹ * X₁`. -/
theorem Unitriangular4.inv_mul_w (X₁ X₂ : Unitriangular4) :
    (X₂⁻¹ * X₁).w = X₁.w - X₂.w := by simp [sub_eq_add_neg, add_comm]
/-- Coordinate $(1, 3)$ of `X₂⁻¹ * X₁`. -/
theorem Unitriangular4.inv_mul_x (X₁ X₂ : Unitriangular4) :
    (X₂⁻¹ * X₁).x = X₁.x - X₂.x + X₂.u * (X₂.v - X₁.v) := by
  simp only [Unitriangular4.mul_x, Unitriangular4.inv_u, Unitriangular4.inv_x]; noncomm_ring
/-- Coordinate $(2, 4)$ of `X₂⁻¹ * X₁`. -/
theorem Unitriangular4.inv_mul_y (X₁ X₂ : Unitriangular4) :
    (X₂⁻¹ * X₁).y = X₁.y - X₂.y + X₂.v (X₂.w - X₁.w) := by
  simp only [Unitriangular4.mul_y, Unitriangular4.inv_v, Unitriangular4.inv_y,
    TopologicalAddEndZOmega.neg_apply, map_sub]; abel
/-- Coordinate $(1, 4)$ of `X₂⁻¹ * X₁`. -/
theorem Unitriangular4.inv_mul_z (X₁ X₂ : Unitriangular4) :
    (X₂⁻¹ * X₁).z = X₁.z - X₂.z + X₂.u (X₂.y - X₁.y) +
      X₂.u (X₂.v (X₁.w - X₂.w)) + X₂.x (X₂.w - X₁.w) := by
  simp only [Unitriangular4.mul_z, Unitriangular4.inv_u, Unitriangular4.inv_x,
    Unitriangular4.inv_z, TopologicalAddEndZOmega.neg_apply, TopologicalAddEndZOmega.sub_apply,
    TopologicalAddEndZOmega.mul_apply, map_sub]; abel
/-- Simplified $(1, 4)$ entry of `X₂⁻¹ * X₁` when `X₁.w = X₂.w`. -/
theorem Unitriangular4.inv_mul_z_of_eq {X₁ X₂ : Unitriangular4} (hw : X₁.w = X₂.w) :
    (X₂⁻¹ * X₁).z = X₁.z - X₂.z + X₂.u (X₂.y - X₁.y) := by
  rw [Unitriangular4.inv_mul_z, hw, _root_.sub_self, map_zero, map_zero, map_zero]; abel

/-- Canonical 6-tuple type underlying `Unitriangular4`. -/
abbrev Unitriangular4Tuple : Type :=
  TopologicalAddEndZOmega × TopologicalAddEndZOmega × (ℕ → ℤ) ×
    TopologicalAddEndZOmega × (ℕ → ℤ) × (ℕ → ℤ)

/-- Canonical coordinate equivalence `Unitriangular4 ≃ Unitriangular4Tuple`. -/
def unitriangular4Equiv : Unitriangular4 ≃ Unitriangular4Tuple where
  toFun X := (X.u, X.v, X.w, X.x, X.y, X.z)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv X := by cases X; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _⟩; rfl

@[simp] theorem unitriangular4Equiv_apply (X : Unitriangular4) :
    unitriangular4Equiv X = (X.u, X.v, X.w, X.x, X.y, X.z) := by rfl
@[simp] theorem unitriangular4Equiv_symm_apply (p : Unitriangular4Tuple) :
    unitriangular4Equiv.symm p =
      ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩ := by rfl

/-- Induced product topology on `Unitriangular4` via `unitriangular4Equiv`. -/
instance instTopologicalSpaceUnitriangular4 : TopologicalSpace Unitriangular4 :=
  TopologicalSpace.induced unitriangular4Equiv inferInstance

/-- Homeomorphism identifying `Unitriangular4` with $L^3 \times (\mathbb{Z}^\omega)^3$. -/
def unitriangular4Homeomorph : Unitriangular4 ≃ₜ Unitriangular4Tuple where
  toEquiv := unitriangular4Equiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp] theorem unitriangular4Homeomorph_apply (X : Unitriangular4) :
    unitriangular4Homeomorph X = (X.u, X.v, X.w, X.x, X.y, X.z) := by rfl
@[simp] theorem unitriangular4Homeomorph_symm_apply (p : Unitriangular4Tuple) :
    unitriangular4Homeomorph.symm p =
      ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩ := by rfl

/-- Continuity of the $(1, 2)$ projection `X ↦ X.u`. -/
theorem continuous_unitriangular4_u : Continuous (fun X : Unitriangular4 ↦ X.u) :=
  continuous_fst.comp unitriangular4Homeomorph.continuous
/-- Continuity of the $(2, 3)$ projection `X ↦ X.v`. -/
theorem continuous_unitriangular4_v : Continuous (fun X : Unitriangular4 ↦ X.v) :=
  continuous_fst.comp <| continuous_snd.comp unitriangular4Homeomorph.continuous
/-- Continuity of the $(3, 4)$ projection `X ↦ X.w`. -/
theorem continuous_unitriangular4_w : Continuous (fun X : Unitriangular4 ↦ X.w) :=
  continuous_fst.comp <| continuous_snd.comp <|
    continuous_snd.comp unitriangular4Homeomorph.continuous
/-- Continuity of the $(1, 3)$ projection `X ↦ X.x`. -/
theorem continuous_unitriangular4_x : Continuous (fun X : Unitriangular4 ↦ X.x) :=
  continuous_fst.comp <| continuous_snd.comp <| continuous_snd.comp <|
    continuous_snd.comp unitriangular4Homeomorph.continuous
/-- Continuity of the $(2, 4)$ projection `X ↦ X.y`. -/
theorem continuous_unitriangular4_y : Continuous (fun X : Unitriangular4 ↦ X.y) :=
  continuous_fst.comp <| continuous_snd.comp <| continuous_snd.comp <| continuous_snd.comp <|
    continuous_snd.comp unitriangular4Homeomorph.continuous
/-- Continuity of the $(1, 4)$ projection `X ↦ X.z`. -/
theorem continuous_unitriangular4_z : Continuous (fun X : Unitriangular4 ↦ X.z) :=
  continuous_snd.comp <| continuous_snd.comp <| continuous_snd.comp <| continuous_snd.comp <|
    continuous_snd.comp unitriangular4Homeomorph.continuous

theorem continuous_unitriangular4_iff {α : Type*} [TopologicalSpace α]
    (f : α → Unitriangular4) :
    Continuous f ↔
      Continuous (fun a ↦ (f a).u) ∧ Continuous (fun a ↦ (f a).v) ∧
      Continuous (fun a ↦ (f a).w) ∧ Continuous (fun a ↦ (f a).x) ∧
      Continuous (fun a ↦ (f a).y) ∧ Continuous (fun a ↦ (f a).z) := by
  rw [unitriangular4Homeomorph.isInducing.continuous_iff]
  change Continuous (fun a ↦ ((f a).u, (f a).v, (f a).w, (f a).x, (f a).y, (f a).z)) ↔ _
  simp only [continuous_prodMk]

/-- Topological group structure on `Unitriangular4`. -/
instance instIsTopologicalGroupUnitriangular4 : IsTopologicalGroup Unitriangular4 where
  continuous_mul := by
    rw [continuous_unitriangular4_iff]
    let p1 := continuous_fst (X := Unitriangular4) (Y := Unitriangular4)
    let p2 := continuous_snd (X := Unitriangular4) (Y := Unitriangular4)
    let cm := continuous_mul_topologicalAddEndZOmega
    let ce := continuous_eval_topologicalAddEndZOmega
    let u1 := continuous_unitriangular4_u.comp p1; let u2 := continuous_unitriangular4_u.comp p2
    let v1 := continuous_unitriangular4_v.comp p1; let v2 := continuous_unitriangular4_v.comp p2
    let w1 := continuous_unitriangular4_w.comp p1; let w2 := continuous_unitriangular4_w.comp p2
    let x1 := continuous_unitriangular4_x.comp p1; let x2 := continuous_unitriangular4_x.comp p2
    let y1 := continuous_unitriangular4_y.comp p1; let y2 := continuous_unitriangular4_y.comp p2
    let z1 := continuous_unitriangular4_z.comp p1; let z2 := continuous_unitriangular4_z.comp p2
    exact ⟨u1.add u2, v1.add v2, w1.add w2, ((cm.comp (u1.prodMk v2)).add x1).add x2,
      ((ce.comp (v1.prodMk w2)).add y1).add y2,
      (((ce.comp (u1.prodMk y2)).add (ce.comp (x1.prodMk w2))).add z1).add z2⟩
  continuous_inv := by
    rw [continuous_unitriangular4_iff]
    let cu := continuous_unitriangular4_u; let cv := continuous_unitriangular4_v
    let cw := continuous_unitriangular4_w; let cx := continuous_unitriangular4_x
    let cy := continuous_unitriangular4_y; let cz := continuous_unitriangular4_z
    let ce := continuous_eval_topologicalAddEndZOmega; let hvw := ce.comp (cv.prodMk cw)
    exact ⟨cu.neg, cv.neg, cw.neg,
      (continuous_mul_topologicalAddEndZOmega.comp (cu.prodMk cv)).sub cx, hvw.sub cy,
      (((ce.comp (cu.prodMk hvw)).neg.add (ce.comp (cu.prodMk cy))).add
        (ce.comp (cx.prodMk cw))).sub cz⟩

private theorem polishSpace_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : PolishSpace X) (hY : PolishSpace Y) : PolishSpace (X × Y) := inferInstance

/-- `Unitriangular4` is a Polish space. -/
instance instPolishSpaceUnitriangular4 : PolishSpace Unitriangular4 :=
  have h4 := polishSpace_prod (inferInstance : PolishSpace TopologicalAddEndZOmega)
    (polishSpace_prod (inferInstance : PolishSpace (ℕ → ℤ)) inferInstance)
  have h2 := polishSpace_prod (inferInstance : PolishSpace TopologicalAddEndZOmega)
    (polishSpace_prod (inferInstance : PolishSpace (ℕ → ℤ)) h4)
  have h1 : PolishSpace Unitriangular4Tuple :=
    polishSpace_prod (inferInstance : PolishSpace TopologicalAddEndZOmega) h2
  @Topology.IsClosedEmbedding.polishSpace Unitriangular4 Unitriangular4Tuple _ _ h1 _
    unitriangular4Homeomorph.isClosedEmbedding

/-- The $n$-th basic open subgroup $U_n \le U$ requiring `u, v, x ∈ L_n` and `w, y, z ∈ G_n`. -/
def unitriangularOpenSubgroup (n : ℕ) : OpenSubgroup Unitriangular4 where
  carrier :=
    { X : Unitriangular4 |
      X.u ∈ endZOmegaAddSubgroup n ∧ X.v ∈ endZOmegaAddSubgroup n ∧
      X.w ∈ zOmegaAddSubgroup n ∧ X.x ∈ endZOmegaAddSubgroup n ∧
      X.y ∈ zOmegaAddSubgroup n ∧ X.z ∈ zOmegaAddSubgroup n }
  one_mem' := ⟨(endZOmegaAddSubgroup n).zero_mem, (endZOmegaAddSubgroup n).zero_mem,
    (zOmegaAddSubgroup n).zero_mem, (endZOmegaAddSubgroup n).zero_mem,
    (zOmegaAddSubgroup n).zero_mem, (zOmegaAddSubgroup n).zero_mem⟩
  mul_mem' {A X} hA hX := by
    let L := endZOmegaAddSubgroup n; let G := zOmegaAddSubgroup n
    rcases hA with ⟨hAu, hAv, hAw, hAx, hAy, hAz⟩; rcases hX with ⟨hXu, hXv, hXw, hXx, hXy, hXz⟩
    exact ⟨L.add_mem hAu hXu, L.add_mem hAv hXv, G.add_mem hAw hXw,
      L.add_mem (L.add_mem (mul_mem_endZOmegaAddSubgroup_of_left_mem hAu X.v) hAx) hXx,
      G.add_mem (G.add_mem (apply_mem_zOmegaAddSubgroup_of_mem hAv X.w) hAy) hXy,
      G.add_mem (G.add_mem (G.add_mem (apply_mem_zOmegaAddSubgroup_of_mem hAu X.y)
        (apply_mem_zOmegaAddSubgroup_of_mem hAx X.w)) hAz) hXz⟩
  inv_mem' {X} hX := by
    let L := endZOmegaAddSubgroup n; let G := zOmegaAddSubgroup n
    rcases hX with ⟨hXu, hXv, hXw, hXx, hXy, hXz⟩
    exact ⟨L.neg_mem hXu, L.neg_mem hXv, G.neg_mem hXw,
      L.sub_mem (mul_mem_endZOmegaAddSubgroup_of_left_mem hXu X.v) hXx,
      G.sub_mem (apply_mem_zOmegaAddSubgroup_of_mem hXv X.w) hXy,
      G.sub_mem (G.add_mem (G.add_mem (G.neg_mem (apply_mem_zOmegaAddSubgroup_of_mem hXu
        (X.v X.w))) (apply_mem_zOmegaAddSubgroup_of_mem hXu X.y))
        (apply_mem_zOmegaAddSubgroup_of_mem hXx X.w)) hXz⟩
  isOpen' :=
    let hoL := (endZOmegaAddSubgroup n).isOpen; let hoG := (zOmegaAddSubgroup n).isOpen
    (hoL.preimage continuous_unitriangular4_u).inter
      ((hoL.preimage continuous_unitriangular4_v).inter
      ((hoG.preimage continuous_unitriangular4_w).inter
      ((hoL.preimage continuous_unitriangular4_x).inter
      ((hoG.preimage continuous_unitriangular4_y).inter
      (hoG.preimage continuous_unitriangular4_z)))))

theorem unitriangularOpenSubgroup_def (n : ℕ) :
    (unitriangularOpenSubgroup n : Set Unitriangular4) =
      { X : Unitriangular4 |
        X.u ∈ endZOmegaAddSubgroup n ∧ X.v ∈ endZOmegaAddSubgroup n ∧
        X.w ∈ zOmegaAddSubgroup n ∧ X.x ∈ endZOmegaAddSubgroup n ∧
        X.y ∈ zOmegaAddSubgroup n ∧ X.z ∈ zOmegaAddSubgroup n } := by rfl
@[simp, grind =]
theorem mem_unitriangularOpenSubgroup_iff {n : ℕ} {X : Unitriangular4} :
    X ∈ unitriangularOpenSubgroup n ↔
      X.u ∈ endZOmegaAddSubgroup n ∧ X.v ∈ endZOmegaAddSubgroup n ∧
      X.w ∈ zOmegaAddSubgroup n ∧ X.x ∈ endZOmegaAddSubgroup n ∧
      X.y ∈ zOmegaAddSubgroup n ∧ X.z ∈ zOmegaAddSubgroup n := by rfl
@[simp] theorem unitriangularOpenSubgroup_zero : unitriangularOpenSubgroup 0 = ⊤ := by ext X; simp

/-- The open subgroup sequence `unitriangularOpenSubgroup` is antitone. -/
theorem antitone_unitriangularOpenSubgroup : Antitone unitriangularOpenSubgroup := by
  intro m n hmn X hX; rw [mem_unitriangularOpenSubgroup_iff] at hX ⊢
  exact ⟨antitone_endZOmegaAddSubgroup hmn hX.1, antitone_endZOmegaAddSubgroup hmn hX.2.1,
    antitone_zOmegaAddSubgroup hmn hX.2.2.1, antitone_endZOmegaAddSubgroup hmn hX.2.2.2.1,
    antitone_zOmegaAddSubgroup hmn hX.2.2.2.2.1, antitone_zOmegaAddSubgroup hmn hX.2.2.2.2.2⟩

/-- `unitriangularOpenSubgroup` is a decreasing group neighborhood basis of `Unitriangular4`. -/
theorem isDGNB_unitriangularOpenSubgroup : IsDGNB unitriangularOpenSubgroup where
  zero_eq_top := unitriangularOpenSubgroup_zero
  antitone := antitone_unitriangularOpenSubgroup
  hasBasis := by
    rw [unitriangular4Homeomorph.nhds_eq_comap 1]
    have hbL := hasBasis_nhds_zero_endZOmegaAddSubgroup
    have hbG := hasBasis_nhds_zero_zOmegaAddSubgroup
    have hb := hbL.prod (hbL.prod (hbG.prod (hbL.prod (hbG.prod hbG))))
    refine Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩
    · obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.mp hS
      rw [show (unitriangular4Homeomorph 1 : Unitriangular4Tuple) = (0, 0, 0, 0, 0, 0) from rfl,
        nhds_prod_eq, nhds_prod_eq, nhds_prod_eq, nhds_prod_eq, nhds_prod_eq] at hT
      obtain ⟨⟨n₁, n₂, n₃, n₄, n₅, n₆⟩, -, hsub⟩ := hb.mem_iff.mp hT; dsimp only at hsub
      refine ⟨max (max n₁ n₂) (max (max n₃ n₄) (max n₅ n₆)), trivial, fun X hX ↦ hTS (hsub ?_)⟩
      change X ∈ unitriangularOpenSubgroup _ at hX; rw [mem_unitriangularOpenSubgroup_iff] at hX
      exact ⟨antitone_endZOmegaAddSubgroup (by omega) hX.1,
        antitone_endZOmegaAddSubgroup (by omega) hX.2.1,
        antitone_zOmegaAddSubgroup (by omega) hX.2.2.1,
        antitone_endZOmegaAddSubgroup (by omega) hX.2.2.2.1,
        antitone_zOmegaAddSubgroup (by omega) hX.2.2.2.2.1,
        antitone_zOmegaAddSubgroup (by omega) hX.2.2.2.2.2⟩
    · exact Filter.mem_comap.mpr
        ⟨unitriangular4Homeomorph.symm ⁻¹' (unitriangularOpenSubgroup n : Set Unitriangular4),
          ((unitriangularOpenSubgroup n).isOpen.preimage
            unitriangular4Homeomorph.symm.continuous).mem_nhds
            (unitriangularOpenSubgroup n).one_mem, fun _ hX ↦ hn hX⟩

/-- `Unitriangular4` is a non-archimedean topological group. -/
instance instNonarchimedeanGroupUnitriangular4 : NonarchimedeanGroup Unitriangular4 where
  is_nonarchimedean _ hU :=
    let ⟨n, hn⟩ := isDGNB_unitriangularOpenSubgroup.exists_subset hU
    ⟨unitriangularOpenSubgroup n, hn⟩

end GroupAndTopology

/-! ### 2. Coset Invariants $N_1, N_2, N_3$ and Lemma 7.4 -/

section InvariantsAndStabilizers

private abbrev UQuot (n : ℕ) := Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup

/-- First coset invariant $N_1(n, X) = n$. -/
def unitriangularN1 (n : ℕ) (_X : Unitriangular4) : ℕ := n
theorem unitriangularN1_def (n : ℕ) (X : Unitriangular4) : unitriangularN1 n X = n := by rfl
@[simp] theorem unitriangularN1_eq (n : ℕ) (X : Unitriangular4) :
    unitriangularN1 n X = n := by rfl

/-- Second coset invariant $N_2(n, X) = \max\{n, R^n(u)\}$. -/
noncomputable def unitriangularN2 (n : ℕ) (X : Unitriangular4) : ℕ :=
  max n (maxRowSupportBound n X.u)

theorem unitriangularN2_def (n : ℕ) (X : Unitriangular4) :
    unitriangularN2 n X = max n (maxRowSupportBound n X.u) := by rfl
/-- Lower bound `n ≤ unitriangularN2 n X`. -/
theorem le_unitriangularN2 (n : ℕ) (X : Unitriangular4) : n ≤ unitriangularN2 n X :=
  le_max_left n _
/-- Bound `maxRowSupportBound n X.u ≤ unitriangularN2 n X`. -/
theorem maxRowSupportBound_u_le_unitriangularN2 (n : ℕ) (X : Unitriangular4) :
    maxRowSupportBound n X.u ≤ unitriangularN2 n X := le_max_right n _

/-- Third coset invariant $N_3(n, X) = \max\{N_2(n, X), R^n(uv - x), R^n(v)\}$. -/
noncomputable def unitriangularN3 (n : ℕ) (X : Unitriangular4) : ℕ :=
  max (unitriangularN2 n X)
    (max (maxRowSupportBound n (X.u * X.v - X.x)) (maxRowSupportBound n X.v))

theorem unitriangularN3_def (n : ℕ) (X : Unitriangular4) :
    unitriangularN3 n X = max (unitriangularN2 n X)
      (max (maxRowSupportBound n (X.u * X.v - X.x)) (maxRowSupportBound n X.v)) := by rfl
/-- Lower bound `unitriangularN2 n X ≤ unitriangularN3 n X`. -/
theorem unitriangularN2_le_unitriangularN3 (n : ℕ) (X : Unitriangular4) :
    unitriangularN2 n X ≤ unitriangularN3 n X := le_max_left _ _
/-- Bound `maxRowSupportBound n (X.u * X.v - X.x) ≤ unitriangularN3 n X`. -/
theorem maxRowSupportBound_uv_sub_x_le_unitriangularN3 (n : ℕ) (X : Unitriangular4) :
    maxRowSupportBound n (X.u * X.v - X.x) ≤ unitriangularN3 n X :=
  (le_max_left _ _).trans (le_max_right _ _)
/-- Bound `maxRowSupportBound n X.v ≤ unitriangularN3 n X`. -/
theorem maxRowSupportBound_v_le_unitriangularN3 (n : ℕ) (X : Unitriangular4) :
    maxRowSupportBound n X.v ≤ unitriangularN3 n X :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Invariants $N_1, N_2, N_3$ are constant on left cosets of `unitriangularOpenSubgroup n`. -/
theorem unitriangularN_eq_of_mk_eq {n : ℕ} {X₁ X₂ : Unitriangular4}
    (h : (QuotientGroup.mk X₁ : Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) =
      QuotientGroup.mk X₂) :
    unitriangularN1 n X₁ = unitriangularN1 n X₂ ∧
      unitriangularN2 n X₁ = unitriangularN2 n X₂ ∧
      unitriangularN3 n X₁ = unitriangularN3 n X₂ := by
  have hmem := OpenSubgroup.mem_toSubgroup.mp (QuotientGroup.eq.mp h.symm)
  rw [mem_unitriangularOpenSubgroup_iff, Unitriangular4.inv_mul_u, Unitriangular4.inv_mul_v,
    Unitriangular4.inv_mul_x] at hmem
  rcases hmem with ⟨hu, hv, -, hx, -, -⟩; have hRu := maxRowSupportBound_eq_of_sub_mem hu
  have hRv := maxRowSupportBound_eq_of_sub_mem hv
  have hdiff : (X₁.u * X₁.v - X₁.x) - (X₂.u * X₂.v - X₂.x) ∈ endZOmegaAddSubgroup n := by
    have heq : (X₁.u * X₁.v - X₁.x) - (X₂.u * X₂.v - X₂.x) =
        -(X₁.x - X₂.x + X₂.u * (X₂.v - X₁.v)) + (X₁.u - X₂.u) * X₁.v := by noncomm_ring
    rw [heq]; exact (endZOmegaAddSubgroup n).add_mem ((endZOmegaAddSubgroup n).neg_mem hx)
      (mul_mem_endZOmegaAddSubgroup_of_left_mem hu X₁.v)
  have hRuv := maxRowSupportBound_eq_of_sub_mem hdiff
  exact ⟨rfl, by simp [unitriangularN2_def, hRu],
    by simp [unitriangularN3_def, unitriangularN2_def, hRu, hRuv, hRv]⟩

/-- `unitriangularN2 n` is constant on left cosets of `unitriangularOpenSubgroup n`. -/
theorem unitriangularN2_eq_of_mk_eq {n : ℕ} {X₁ X₂ : Unitriangular4}
    (h : (QuotientGroup.mk X₁ : Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) =
      QuotientGroup.mk X₂) :
    unitriangularN2 n X₁ = unitriangularN2 n X₂ := (unitriangularN_eq_of_mk_eq h).2.1
/-- `unitriangularN3 n` is constant on left cosets of `unitriangularOpenSubgroup n`. -/
theorem unitriangularN3_eq_of_mk_eq {n : ℕ} {X₁ X₂ : Unitriangular4}
    (h : (QuotientGroup.mk X₁ : Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) =
      QuotientGroup.mk X₂) :
    unitriangularN3 n X₁ = unitriangularN3 n X₂ := (unitriangularN_eq_of_mk_eq h).2.2

/-- Coset representative $F_1(A, X)$ preserving $u, v, w$ when $A \in U_p$ ($p \ge n$). -/
def unitriangularF1 (A X : Unitriangular4) : Unitriangular4 where
  u := X.u; v := X.v; w := X.w; x := -(X.u * A.v) + X.x; y := X.y - X.v A.w
  z := -(X.u (A.v X.w)) - X.u A.y + X.u (A.v A.w) - X.x A.w + X.z

/-- Coset representative $F_2(A, X)$ preserving $u, v, w, x$ when $p \ge N_2(n, X)$. -/
def unitriangularF2 (A X : Unitriangular4) : Unitriangular4 where
  u := X.u; v := X.v; w := X.w; x := X.x; y := X.y - X.v A.w; z := -(X.x A.w) + X.z

/-- Coset representative $F_3(A, X)$ preserving $u, v, w, x, y$ when $p \ge \max(N_2, R^n(v))$. -/
def unitriangularF3 (A X : Unitriangular4) : Unitriangular4 where
  u := X.u; v := X.v; w := X.w; x := X.x; y := X.y; z := (X.u * X.v - X.x) A.w + X.z

private theorem mk_eq_of_entries {n : ℕ} {Y Z : Unitriangular4}
    (hu : Z.u = Y.u) (hv : Z.v = Y.v) (hw : Z.w = Y.w)
    (hx : (Y⁻¹ * Z).x ∈ endZOmegaAddSubgroup n) (hy : (Y⁻¹ * Z).y ∈ zOmegaAddSubgroup n)
    (hz : (Y⁻¹ * Z).z ∈ zOmegaAddSubgroup n) :
    (QuotientGroup.mk Z : UQuot n) = QuotientGroup.mk Y := by
  symm; rw [QuotientGroup.eq, OpenSubgroup.mem_toSubgroup, mem_unitriangularOpenSubgroup_iff]
  refine ⟨?_, ?_, ?_, hx, hy, hz⟩
  · rw [Unitriangular4.inv_mul_u, hu, _root_.sub_self]; exact (endZOmegaAddSubgroup n).zero_mem
  · rw [Unitriangular4.inv_mul_v, hv, _root_.sub_self]; exact (endZOmegaAddSubgroup n).zero_mem
  · rw [Unitriangular4.inv_mul_w, hw, _root_.sub_self]; exact (zOmegaAddSubgroup n).zero_mem

private theorem le_of_forall_mk_mul_u_eq {n p : ℕ} (X : Unitriangular4)
    (F : Unitriangular4 → Unitriangular4) (hFu : ∀ A, (F A).u = X.u)
    (hall : ∀ A ∈ unitriangularOpenSubgroup p,
      (QuotientGroup.mk (A * X) : UQuot n) = QuotientGroup.mk (F A)) : n ≤ p := by
  let A : Unitriangular4 := ⟨singleEndZOmega p 0, 0, 0, 0, 0, 0⟩
  have hA : A ∈ unitriangularOpenSubgroup p :=
    ⟨singleEndZOmega_mem_endZOmegaAddSubgroup_iff.mpr le_rfl, (endZOmegaAddSubgroup p).zero_mem,
      (zOmegaAddSubgroup p).zero_mem, (endZOmegaAddSubgroup p).zero_mem,
      (zOmegaAddSubgroup p).zero_mem, (zOmegaAddSubgroup p).zero_mem⟩
  have hmem := OpenSubgroup.mem_toSubgroup.mp (QuotientGroup.eq.mp (hall A hA).symm)
  exact singleEndZOmega_mem_endZOmegaAddSubgroup_iff.mp (by
    simpa [A, Unitriangular4.inv_mul_u, hFu A] using
      (mem_unitriangularOpenSubgroup_iff.mp hmem).1)

private theorem unitriangularN2_le_of_forall_mk_mul_eq {n p : ℕ} (X : Unitriangular4)
    (F : Unitriangular4 → Unitriangular4)
    (hFu : ∀ A, (F A).u = X.u) (hFv : ∀ A, (F A).v = X.v) (hFx : ∀ A, (F A).x = X.x)
    (hall : ∀ A ∈ unitriangularOpenSubgroup p,
      (QuotientGroup.mk (A * X) : UQuot n) = QuotientGroup.mk (F A)) :
    unitriangularN2 n X ≤ p := by
  refine max_le (le_of_forall_mk_mul_u_eq X F hFu hall) ?_
  rw [← forall_mul_mem_endZOmegaAddSubgroup_iff_maxRowSupportBound_le]; intro b hb
  let A : Unitriangular4 := ⟨0, b, 0, 0, 0, 0⟩
  have hmem :=
    OpenSubgroup.mem_toSubgroup.mp (QuotientGroup.eq.mp (hall A (by simp [A, hb])).symm)
  have hx := (mem_unitriangularOpenSubgroup_iff.mp hmem).2.2.2.1
  rw [show ((F A)⁻¹ * (A * X)).x = -(X.u * b) by
    rw [Unitriangular4.inv_mul_x]
    simp only [A, Unitriangular4.mul_v, Unitriangular4.mul_x, hFu A, hFv A, hFx A]; noncomm_ring]
    at hx
  simpa using (endZOmegaAddSubgroup n).neg_mem hx

private theorem maxRowSupportBound_v_le_of_forall_mk_mul_y_eq {n p : ℕ} (X : Unitriangular4)
    (F : Unitriangular4 → Unitriangular4)
    (hFv : ∀ A, (F A).v = X.v) (hFw : ∀ A, (F A).w = X.w) (hFy : ∀ A, (F A).y = X.y)
    (hall : ∀ A ∈ unitriangularOpenSubgroup p,
      (QuotientGroup.mk (A * X) : UQuot n) = QuotientGroup.mk (F A)) :
    maxRowSupportBound n X.v ≤ p := by
  rw [← forall_apply_mem_zOmegaAddSubgroup_iff_maxRowSupportBound_le]; intro c hc
  let A : Unitriangular4 := ⟨0, 0, c, 0, 0, 0⟩
  have hmem :=
    OpenSubgroup.mem_toSubgroup.mp (QuotientGroup.eq.mp (hall A (by simp [A, hc])).symm)
  have hy := (mem_unitriangularOpenSubgroup_iff.mp hmem).2.2.2.2.1
  rw [show ((F A)⁻¹ * (A * X)).y = -(X.v c) by
    rw [Unitriangular4.inv_mul_y]
    simp only [A, Unitriangular4.mul_w, Unitriangular4.mul_y, hFv A, hFw A, hFy A,
      TopologicalAddEndZOmega.zero_apply, zero_add, add_zero,
      show X.w - (c + X.w) = -c by abel, map_neg]; abel] at hy
  simpa using (zOmegaAddSubgroup n).neg_mem hy

private theorem mk_mul_eq_F1_iff (n p : ℕ) (X : Unitriangular4) :
    n ≤ p ↔ ∀ A ∈ unitriangularOpenSubgroup p,
      (QuotientGroup.mk (A * X) : UQuot n) = QuotientGroup.mk (unitriangularF1 A X) := by
  refine ⟨fun hnp A hA ↦ ?_,
    fun hall ↦ le_of_forall_mk_mul_u_eq X (fun A ↦ unitriangularF1 A X) (fun _ ↦ rfl) hall⟩
  rcases mem_unitriangularOpenSubgroup_iff.mp (antitone_unitriangularOpenSubgroup hnp hA) with
    ⟨hu, hv, hw, hx, hy, hz⟩
  symm; rw [QuotientGroup.eq, OpenSubgroup.mem_toSubgroup, mem_unitriangularOpenSubgroup_iff]
  refine ⟨by simpa [Unitriangular4.inv_mul_u, unitriangularF1] using hu,
    by simpa [Unitriangular4.inv_mul_v, unitriangularF1] using hv,
    by simpa [Unitriangular4.inv_mul_w, unitriangularF1] using hw, ?_, ?_, ?_⟩
  · rw [show ((unitriangularF1 A X)⁻¹ * (A * X)).x = A.u * X.v + A.x by
      rw [Unitriangular4.inv_mul_x]
      simp only [Unitriangular4.mul_v, Unitriangular4.mul_x, unitriangularF1]; noncomm_ring]
    exact (endZOmegaAddSubgroup n).add_mem (mul_mem_endZOmegaAddSubgroup_of_left_mem hu X.v) hx
  · rw [show ((unitriangularF1 A X)⁻¹ * (A * X)).y = A.v X.w + A.y by
      rw [Unitriangular4.inv_mul_y]
      simp only [Unitriangular4.mul_w, Unitriangular4.mul_y, unitriangularF1, map_sub, map_add]
      abel]
    exact (zOmegaAddSubgroup n).add_mem (apply_mem_zOmegaAddSubgroup_of_mem hv X.w) hy
  · rw [show ((unitriangularF1 A X)⁻¹ * (A * X)).z = A.u X.y + A.x X.w + A.z by
      rw [Unitriangular4.inv_mul_z]
      simp only [Unitriangular4.mul_w, Unitriangular4.mul_y, Unitriangular4.mul_z,
        unitriangularF1, TopologicalAddEndZOmega.neg_apply, TopologicalAddEndZOmega.add_apply,
        TopologicalAddEndZOmega.mul_apply, map_add, map_sub]; abel]
    exact (zOmegaAddSubgroup n).add_mem ((zOmegaAddSubgroup n).add_mem
      (apply_mem_zOmegaAddSubgroup_of_mem hu X.y) (apply_mem_zOmegaAddSubgroup_of_mem hx X.w)) hz

private theorem unitriangularN2_le_iff_mk_mul_eq_F2 (n p : ℕ) (X : Unitriangular4) :
    unitriangularN2 n X ≤ p ↔ ∀ A ∈ unitriangularOpenSubgroup p,
      (QuotientGroup.mk (A * X) : UQuot n) = QuotientGroup.mk (unitriangularF2 A X) := by
  refine ⟨fun hNp A hA ↦ ?_, fun hall ↦ unitriangularN2_le_of_forall_mk_mul_eq X
    (fun A ↦ unitriangularF2 A X) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hall⟩
  have hRu := (maxRowSupportBound_u_le_unitriangularN2 n X).trans hNp
  rw [(mk_mul_eq_F1_iff n p X).mp ((le_unitriangularN2 n X).trans hNp) A hA]
  rcases mem_unitriangularOpenSubgroup_iff.mp hA with ⟨-, hAv, -, -, hAy, -⟩
  refine mk_eq_of_entries rfl rfl rfl ?_ ?_ ?_
  · rw [show ((unitriangularF2 A X)⁻¹ * unitriangularF1 A X).x = -(X.u * A.v) by
      rw [Unitriangular4.inv_mul_x]; simp [unitriangularF1, unitriangularF2]]
    exact (endZOmegaAddSubgroup n).neg_mem
      (forall_mul_mem_endZOmegaAddSubgroup_iff_maxRowSupportBound_le.mpr hRu A.v hAv)
  · rw [show ((unitriangularF2 A X)⁻¹ * unitriangularF1 A X).y = 0 by
      rw [Unitriangular4.inv_mul_y]; simp [unitriangularF1, unitriangularF2]]
    exact (zOmegaAddSubgroup n).zero_mem
  · rw [show ((unitriangularF2 A X)⁻¹ * unitriangularF1 A X).z =
        -(X.u (A.v X.w)) - X.u A.y + X.u (A.v A.w) by
      rw [Unitriangular4.inv_mul_z_of_eq (X₁ := unitriangularF1 A X)
        (X₂ := unitriangularF2 A X) rfl]
      simp [unitriangularF1, unitriangularF2]]
    have hsub := forall_apply_mem_zOmegaAddSubgroup_iff_maxRowSupportBound_le.mpr hRu
    exact (zOmegaAddSubgroup n).add_mem ((zOmegaAddSubgroup n).sub_mem
      ((zOmegaAddSubgroup n).neg_mem (hsub _ (apply_mem_zOmegaAddSubgroup_of_mem hAv X.w)))
      (hsub _ hAy)) (hsub _ (apply_mem_zOmegaAddSubgroup_of_mem hAv A.w))

private theorem unitriangularN2_and_v_le_iff_mk_mul_eq_F3 (n p : ℕ) (X : Unitriangular4) :
    unitriangularN2 n X ≤ p ∧ maxRowSupportBound n X.v ≤ p ↔
      ∀ A ∈ unitriangularOpenSubgroup p,
        (QuotientGroup.mk (A * X) : UQuot n) = QuotientGroup.mk (unitriangularF3 A X) := by
  refine ⟨fun ⟨hN2, hRv⟩ A hA ↦ ?_, fun hall ↦ ⟨unitriangularN2_le_of_forall_mk_mul_eq X
      (fun A ↦ unitriangularF3 A X) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hall,
    maxRowSupportBound_v_le_of_forall_mk_mul_y_eq X (fun A ↦ unitriangularF3 A X)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hall⟩⟩
  rw [(unitriangularN2_le_iff_mk_mul_eq_F2 n p X).mp hN2 A hA]
  have hAw : A.w ∈ zOmegaAddSubgroup p := (mem_unitriangularOpenSubgroup_iff.mp hA).2.2.1
  refine mk_eq_of_entries rfl rfl rfl ?_ ?_ ?_
  · rw [show ((unitriangularF3 A X)⁻¹ * unitriangularF2 A X).x = 0 by
      rw [Unitriangular4.inv_mul_x]; simp [unitriangularF2, unitriangularF3]]
    exact (endZOmegaAddSubgroup n).zero_mem
  · rw [show ((unitriangularF3 A X)⁻¹ * unitriangularF2 A X).y = -(X.v A.w) by
      rw [Unitriangular4.inv_mul_y]; simp [unitriangularF2, unitriangularF3]]
    exact (zOmegaAddSubgroup n).neg_mem
      (forall_apply_mem_zOmegaAddSubgroup_iff_maxRowSupportBound_le.mpr hRv A.w hAw)
  · rw [show ((unitriangularF3 A X)⁻¹ * unitriangularF2 A X).z = 0 by
      rw [Unitriangular4.inv_mul_z_of_eq (X₁ := unitriangularF2 A X)
        (X₂ := unitriangularF3 A X) rfl]
      simp only [unitriangularF2, unitriangularF3, TopologicalAddEndZOmega.sub_apply,
        TopologicalAddEndZOmega.mul_apply]; abel]
    exact (zOmegaAddSubgroup n).zero_mem

/-- `unitriangularN3 n X ≤ p` holds iff `unitriangularOpenSubgroup p` fixes `X U_n`. -/
theorem unitriangularN3_le_iff_forall_smul_mk_eq (n p : ℕ) (X : Unitriangular4) :
    unitriangularN3 n X ≤ p ↔
      ∀ A ∈ unitriangularOpenSubgroup p,
        A • (QuotientGroup.mk X : Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) =
          QuotientGroup.mk X := by
  constructor
  · intro hN3 A hA
    change (QuotientGroup.mk (A * X) : UQuot n) = QuotientGroup.mk X
    rw [(unitriangularN2_and_v_le_iff_mk_mul_eq_F3 n p X).mp
      ⟨(unitriangularN2_le_unitriangularN3 n X).trans hN3,
        (maxRowSupportBound_v_le_unitriangularN3 n X).trans hN3⟩ A hA]
    refine mk_eq_of_entries rfl rfl rfl ?_ ?_ ?_
    · rw [show (X⁻¹ * unitriangularF3 A X).x = 0 by
        rw [Unitriangular4.inv_mul_x]; simp [unitriangularF3]]
      exact (endZOmegaAddSubgroup n).zero_mem
    · rw [show (X⁻¹ * unitriangularF3 A X).y = 0 by
        rw [Unitriangular4.inv_mul_y]; simp [unitriangularF3]]
      exact (zOmegaAddSubgroup n).zero_mem
    · rw [show (X⁻¹ * unitriangularF3 A X).z = (X.u * X.v - X.x) A.w by
        rw [Unitriangular4.inv_mul_z_of_eq (X₁ := unitriangularF3 A X) (X₂ := X) rfl]
        simp [unitriangularF3]]
      exact forall_apply_mem_zOmegaAddSubgroup_iff_maxRowSupportBound_le.mpr
        ((maxRowSupportBound_uv_sub_x_le_unitriangularN3 n X).trans hN3)
        A.w (mem_unitriangularOpenSubgroup_iff.mp hA).2.2.1
  · intro hall
    have hN2 := unitriangularN2_le_of_forall_mk_mul_eq X (fun _ ↦ X)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hall
    have hRv := maxRowSupportBound_v_le_of_forall_mk_mul_y_eq X (fun _ ↦ X)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hall
    refine max_le hN2 (max_le ?_ hRv)
    rw [← forall_apply_mem_zOmegaAddSubgroup_iff_maxRowSupportBound_le]; intro c hc
    let A : Unitriangular4 := ⟨0, 0, c, 0, 0, 0⟩
    have hA : A ∈ unitriangularOpenSubgroup p := by simp [A, hc]
    have hF := ((unitriangularN2_and_v_le_iff_mk_mul_eq_F3 n p X).mp
      ⟨hN2, hRv⟩ A hA).symm.trans (hall A hA)
    have hz := (mem_unitriangularOpenSubgroup_iff.mp
      (OpenSubgroup.mem_toSubgroup.mp (QuotientGroup.eq.mp hF.symm))).2.2.2.2.2
    rw [Unitriangular4.inv_mul_z_of_eq (X₁ := unitriangularF3 A X) (X₂ := X) rfl] at hz
    simpa [A, unitriangularF3] using hz

/-- `unitriangularN3 n X` is the least `p` such that `U_p` stabilizes `X U_n`. -/
theorem sInf_stabilizer_mk_eq_unitriangularN3 (n : ℕ) (X : Unitriangular4) :
    sInf { p : ℕ | ∀ A ∈ unitriangularOpenSubgroup p,
      A • (QuotientGroup.mk X : Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) =
        QuotientGroup.mk X } = unitriangularN3 n X :=
  le_antisymm (Nat.sInf_le ((unitriangularN3_le_iff_forall_smul_mk_eq n _ X).mp le_rfl))
    (le_csInf ⟨unitriangularN3 n X, (unitriangularN3_le_iff_forall_smul_mk_eq n _ X).mp le_rfl⟩
      fun p hp ↦ (unitriangularN3_le_iff_forall_smul_mk_eq n p X).mpr hp)

/-- `unitriangularN3 n` is invariant under the action of `U_{N_2(n, X)}` on `U / U_n`. -/
theorem unitriangularN3_eq_of_smul_mk_eq_N2 {n : ℕ} {X X' : Unitriangular4}
    (h : ∃ A ∈ unitriangularOpenSubgroup (unitriangularN2 n X),
      A • (QuotientGroup.mk X : Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) =
        QuotientGroup.mk X') :
    unitriangularN3 n X' = unitriangularN3 n X := by
  obtain ⟨A, hA, hAX⟩ := h
  change (QuotientGroup.mk (A * X) : UQuot n) = QuotientGroup.mk X' at hAX
  exact unitriangularN3_eq_of_mk_eq (X₂ := unitriangularF2 A X) (hAX.symm.trans
    ((unitriangularN2_le_iff_mk_mul_eq_F2 n (unitriangularN2 n X) X).mp le_rfl A hA))

/-- `unitriangularN2 n` is invariant under the action of `U_n` on `U / U_n`. -/
theorem unitriangularN2_eq_of_smul_mk_eq {n : ℕ} {X X' : Unitriangular4}
    (h : ∃ A ∈ unitriangularOpenSubgroup n,
      A • (QuotientGroup.mk X : Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) =
        QuotientGroup.mk X') :
    unitriangularN2 n X' = unitriangularN2 n X := by
  obtain ⟨A, hA, hAX⟩ := h
  change (QuotientGroup.mk (A * X) : UQuot n) = QuotientGroup.mk X' at hAX
  exact unitriangularN2_eq_of_mk_eq (X₂ := unitriangularF1 A X)
    (hAX.symm.trans ((mk_mul_eq_F1_iff n n X).mp le_rfl A hA))

end InvariantsAndStabilizers

/-! ### 3. Orbit-Tree Node Ranks (Lemma 7.5) and Proper $3$-CLI Proof (Lemma 7.6) -/

section OrbitTreeRankComputation

private abbrev USeq (n p : ℕ) := groupOrbitSeq unitriangularOpenSubgroup (UQuot n) p
private abbrev URel (n : ℕ) := GroupOrbitTreeRel unitriangularOpenSubgroup (UQuot n)
private abbrev UTree (n : ℕ) := GroupOrbitTree unitriangularOpenSubgroup (UQuot n)

theorem isNonsingleton_unitriangular_iff (n p : ℕ) (X : Unitriangular4) :
    IsNonsingletonEquivClass
      (groupOrbitSeq unitriangularOpenSubgroup
        (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) p)
      (equivClass (groupOrbitSeq unitriangularOpenSubgroup
        (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) p) (QuotientGroup.mk X)) ↔
      p < unitriangularN3 n X := by
  rw [isNonsingletonEquivClass_equivClass_iff]; constructor
  · rintro ⟨q, hq_ne, hq_rel⟩; obtain ⟨A, hA, rfl⟩ := groupOrbitSeq_rel.mp hq_rel
    by_contra hge
    exact hq_ne ((unitriangularN3_le_iff_forall_smul_mk_eq n p X).mp (le_of_not_gt hge) A hA)
  · intro hlt
    have hnot : ¬ ∀ A ∈ unitriangularOpenSubgroup p,
        A • (QuotientGroup.mk X : UQuot n) = QuotientGroup.mk X :=
      fun hall ↦ (not_le_of_gt hlt) ((unitriangularN3_le_iff_forall_smul_mk_eq n p X).mpr hall)
    push Not at hnot; obtain ⟨A, hA, hne⟩ := hnot
    exact ⟨A • QuotientGroup.mk X, hne, groupOrbitSeq_rel.mpr ⟨A, hA, rfl⟩⟩

private theorem omega0_mul_two_eq :
    Ordinal.omega0 * (2 : Ordinal.{0}) = Ordinal.omega0 + Ordinal.omega0 := by
  have h2 : (2 : Ordinal.{0}) = Order.succ 1 := by rw [Order.succ_eq_add_one]; norm_num
  rw [h2, Ordinal.mul_succ, mul_one]

private theorem single_u_mem_open {p k : ℕ} :
    (⟨singleEndZOmega p k, 0, 0, 0, 0, 0⟩ : Unitriangular4) ∈ unitriangularOpenSubgroup p :=
  ⟨singleEndZOmega_mem_endZOmegaAddSubgroup_iff.mpr le_rfl, (endZOmegaAddSubgroup p).zero_mem,
    (zOmegaAddSubgroup p).zero_mem, (endZOmegaAddSubgroup p).zero_mem,
    (zOmegaAddSubgroup p).zero_mem, (zOmegaAddSubgroup p).zero_mem⟩

private theorem single_v_mem_open {p k : ℕ} :
    (⟨0, singleEndZOmega p k, 0, 0, 0, 0⟩ : Unitriangular4) ∈ unitriangularOpenSubgroup p :=
  ⟨(endZOmegaAddSubgroup p).zero_mem, singleEndZOmega_mem_endZOmegaAddSubgroup_iff.mpr le_rfl,
    (zOmegaAddSubgroup p).zero_mem, (endZOmegaAddSubgroup p).zero_mem,
    (zOmegaAddSubgroup p).zero_mem, (zOmegaAddSubgroup p).zero_mem⟩

private theorem pred_lt_N3 {n : ℕ} (hn : 1 ≤ n) (X : Unitriangular4) :
    n - 1 < unitriangularN3 n X := by
  have := le_unitriangularN2 n X; have := unitriangularN2_le_unitriangularN3 n X; omega

private theorem lt_N3_of_lt_u {n : ℕ} {X : Unitriangular4} (hu : n < maxRowSupportBound n X.u) :
    n < unitriangularN3 n X := by
  have := maxRowSupportBound_u_le_unitriangularN2 n X
  have := unitriangularN2_le_unitriangularN3 n X; omega

private theorem unpack_unitriangular_rel {n p : ℕ} {X : Unitriangular4} (hp_n : n ≤ p)
    {s t : UTree n} (hs : s.val = (p, equivClass (USeq n p) (QuotientGroup.mk X)))
    (hst : URel n s t) :
    ∃ X' : Unitriangular4, p < t.val.1 ∧ t.val.1 < unitriangularN3 n X' ∧
      unitriangularN2 n X' = unitriangularN2 n X ∧
      (unitriangularN2 n X ≤ p → unitriangularN3 n X' = unitriangularN3 n X) ∧
      ∃ hns : IsNonsingletonEquivClass (USeq n t.val.1)
          (equivClass (USeq n t.val.1) (QuotientGroup.mk X')),
        t = ⟨(t.val.1, equivClass (USeq n t.val.1) (QuotientGroup.mk X')), hns⟩ := by
  obtain ⟨q, hq⟩ := t.2.1; obtain ⟨X', rfl⟩ := QuotientGroup.mk_surjective q
  have hlt1 : p < t.val.1 := by have := hst.1; rw [hs] at this; exact this
  have ht_mem : (QuotientGroup.mk X' : UQuot n) ∈ s.val.2 := hst.2 (hq ▸ self_mem_equivClass _ _)
  rw [hs, mem_equivClass_iff, groupOrbitSeq_rel] at ht_mem; obtain ⟨A, hA, hAX⟩ := ht_mem
  exact ⟨X', hlt1, (isNonsingleton_unitriangular_iff n t.val.1 X').mp (hq ▸ t.2),
    unitriangularN2_eq_of_smul_mk_eq ⟨A, antitone_unitriangularOpenSubgroup hp_n hA, hAX⟩,
    fun hp2 ↦ unitriangularN3_eq_of_smul_mk_eq_N2
      ⟨A, antitone_unitriangularOpenSubgroup hp2 hA, hAX⟩,
    hq ▸ t.2, Subtype.ext (Prod.ext rfl hq)⟩

private theorem rel_mk_left_mul {n p q : ℕ} (hpq : p < q) {X A : Unitriangular4}
    (hA : A ∈ unitriangularOpenSubgroup p)
    (hs : p < unitriangularN3 n X) (ht : q < unitriangularN3 n (A * X)) :
    URel n ⟨(p, equivClass (USeq n p) (QuotientGroup.mk X)),
        (isNonsingleton_unitriangular_iff n p X).mpr hs⟩
      ⟨(q, equivClass (USeq n q) (QuotientGroup.mk (A * X))),
        (isNonsingleton_unitriangular_iff n q (A * X)).mpr ht⟩ := by
  refine ⟨hpq, fun y hy ↦ ?_⟩
  rw [mem_equivClass_iff, groupOrbitSeq_rel] at hy ⊢; obtain ⟨B, hB, rfl⟩ := hy
  exact ⟨B * A, (unitriangularOpenSubgroup p).mul_mem
    (antitone_unitriangularOpenSubgroup hpq.le hB) hA, by rw [mul_smul]; rfl⟩

private theorem rel_mk_succ {n p : ℕ} {X : Unitriangular4}
    (hs : p < unitriangularN3 n X) (ht : p + 1 < unitriangularN3 n X) :
    URel n ⟨(p, equivClass (USeq n p) (QuotientGroup.mk X)),
        (isNonsingleton_unitriangular_iff n p X).mpr hs⟩
      ⟨(p + 1, equivClass (USeq n (p + 1)) (QuotientGroup.mk X)),
        (isNonsingleton_unitriangular_iff n (p + 1) X).mpr ht⟩ :=
  ⟨Nat.lt_succ_self p, equivClass_mono
    (antitone_groupOrbitSeq antitone_unitriangularOpenSubgroup (UQuot n) (Nat.le_succ p)) _⟩

/-- Every quotient orbit tree $T_{\mathcal{U}}^{U / U_n}$ is well-founded. -/
theorem isWellFoundedTree_unitriangularQuotient (n : ℕ) :
    IsWellFoundedTree (GroupOrbitTreeRel unitriangularOpenSubgroup
      (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup)) := by
  rw [isWellFoundedTree_iff_no_strictMono_chain]; rintro ⟨f, hf⟩
  have hmono : StrictMono (fun r ↦ (f r).val.1) := strictMono_nat_of_lt_succ fun r ↦ (hf r).1
  have hchain : ∀ ⦃a b : ℕ⦄, a ≤ b → (f b).val.2 ⊆ (f a).val.2 := fun a b hab ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact Subset.rfl | succ k _ ih => exact (hf k).2.trans ih
  obtain ⟨q₁, hq₁⟩ := (f n).2.1; obtain ⟨X₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  let k₂ := max n (unitriangularN2 n X₁)
  obtain ⟨q₂, hq₂⟩ := (f k₂).2.1; obtain ⟨X₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  have hmem₁ : (QuotientGroup.mk X₂ : UQuot n) ∈ (f n).val.2 :=
    hchain (le_max_left n _) (hq₂ ▸ self_mem_equivClass _ _)
  rw [hq₁, mem_equivClass_iff, groupOrbitSeq_rel] at hmem₁; obtain ⟨A₂, hA₂, hAX₂⟩ := hmem₁
  have hN2_X2 := unitriangularN2_eq_of_smul_mk_eq
    ⟨A₂, antitone_unitriangularOpenSubgroup (hmono.id_le n) hA₂, hAX₂⟩
  let k₃ := max k₂ (unitriangularN3 n X₂)
  obtain ⟨q₃, hq₃⟩ := (f k₃).2.1; obtain ⟨X₃, rfl⟩ := QuotientGroup.mk_surjective q₃
  have hmem₂ : (QuotientGroup.mk X₃ : UQuot n) ∈ (f k₂).val.2 :=
    hchain (le_max_left k₂ _) (hq₃ ▸ self_mem_equivClass _ _)
  rw [hq₂, mem_equivClass_iff, groupOrbitSeq_rel] at hmem₂; obtain ⟨A₃, hA₃, hAX₃⟩ := hmem₂
  have hN3_X3 := unitriangularN3_eq_of_smul_mk_eq_N2 ⟨A₃, antitone_unitriangularOpenSubgroup
    (hN2_X2.symm ▸ (le_max_right n _).trans (hmono.id_le k₂)) hA₃, hAX₃⟩
  have hk₃ := (le_max_right k₂ _).trans (hmono.id_le k₃)
  have hlt := (isNonsingleton_unitriangular_iff n (f k₃).val.1 X₃).mp (hq₃ ▸ (f k₃).2); omega

private theorem treeNodeRank_unitriangular_ge_N2_eq (n : ℕ) :
    ∀ (d p : ℕ) (X : Unitriangular4), unitriangularN2 n X ≤ p →
      ∀ (hlt : p < unitriangularN3 n X), unitriangularN3 n X - p - 1 = d →
      treeNodeRank (URel n) ⟨(p, equivClass (USeq n p) (QuotientGroup.mk X)),
        (isNonsingleton_unitriangular_iff n p X).mpr hlt⟩ = (d : Ordinal.{0}) := by
  have hwf := isWellFoundedTree_unitriangularQuotient n
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p X hp hlt hd
    let s : UTree n := ⟨(p, equivClass (USeq n p) (QuotientGroup.mk X)),
      (isNonsingleton_unitriangular_iff n p X).mpr hlt⟩
    change treeNodeRank (URel n) s = (d : Ordinal.{0})
    rw [treeNodeRank_eq hwf s]; apply le_antisymm
    · refine Ordinal.iSup_le fun ⟨t, hst⟩ ↦ ?_
      obtain ⟨X', _, ht3, _, hN3_fn, _, ht_eq⟩ :=
        unpack_unitriangular_rel ((le_unitriangularN2 n X).trans hp) rfl hst
      have := hN3_fn hp
      have htr := ih (unitriangularN3 n X' - t.val.1 - 1) (by omega) t.val.1 X' (by omega) ht3 rfl
      rw [← ht_eq] at htr; rw [htr, Order.succ_eq_add_one, ← Nat.cast_add_one, Nat.cast_le]; omega
    · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · exact zero_le
      · have hlt1 : p + 1 < unitriangularN3 n X := by omega
        have htr :=
          ih (d - 1) (Nat.sub_lt hd_pos Nat.one_pos) (p + 1) X (by omega) hlt1 (by omega)
        have hle := Ordinal.le_iSup (fun u : { u : UTree n // URel n s u } ↦
          Order.succ (treeNodeRank (URel n) u.1)) ⟨_, rel_mk_succ hlt hlt1⟩
        rwa [htr, Order.succ_eq_add_one, ← Nat.cast_add_one, Nat.sub_add_cancel hd_pos] at hle

/-- At level $N_2(n, X)$, `orbitTreeNodeRankOrZero` equals $N_3(n, X) - N_2(n, X) - 1$. -/
theorem orbitTreeNodeRankOrZero_unitriangular_N2_eq (n : ℕ) (X : Unitriangular4) :
    orbitTreeNodeRankOrZero
        (groupOrbitSeq unitriangularOpenSubgroup
          (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup))
        (unitriangularN2 n X)
        (equivClass (groupOrbitSeq unitriangularOpenSubgroup
          (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup)
          (unitriangularN2 n X)) (QuotientGroup.mk X)) =
      ((unitriangularN3 n X - unitriangularN2 n X - 1 : ℕ) : Ordinal.{0}) := by
  by_cases hlt : unitriangularN2 n X < unitriangularN3 n X
  · rw [orbitTreeNodeRankOrZero_of_isNonsingleton
      ((isNonsingleton_unitriangular_iff n (unitriangularN2 n X) X).mpr hlt)]
    exact treeNodeRank_unitriangular_ge_N2_eq n _ (unitriangularN2 n X) X le_rfl hlt rfl
  · rw [orbitTreeNodeRankOrZero_of_not_isNonsingleton
        (fun hns ↦ hlt ((isNonsingleton_unitriangular_iff n (unitriangularN2 n X) X).mp hns)),
      show unitriangularN3 n X - unitriangularN2 n X - 1 = 0 by omega, Nat.cast_zero]

/-- When $N_2(n, X) < N_3(n, X)$, the node rank at $N_2(n, X)$ is $N_3 - N_2 - 1$. -/
theorem treeNodeRank_unitriangular_N2_eq {n : ℕ} {X : Unitriangular4}
    (hlt : unitriangularN2 n X < unitriangularN3 n X) :
    treeNodeRank (GroupOrbitTreeRel unitriangularOpenSubgroup
        (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup))
        ⟨(unitriangularN2 n X, equivClass (groupOrbitSeq unitriangularOpenSubgroup
          (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup)
          (unitriangularN2 n X)) (QuotientGroup.mk X)),
          (isNonsingleton_unitriangular_iff n (unitriangularN2 n X) X).mpr hlt⟩ =
      ((unitriangularN3 n X - unitriangularN2 n X - 1 : ℕ) : Ordinal.{0}) :=
  treeNodeRank_unitriangular_ge_N2_eq n _ (unitriangularN2 n X) X le_rfl hlt rfl

/-- If $n \ge 1$ and $n < R^n(X.u)$, the node rank at $N_2(n, X) - 1$ equals $\omega$. -/
theorem treeNodeRank_unitriangular_N2_pred_eq_omega0 {n : ℕ} (hn : 1 ≤ n) {X : Unitriangular4}
    (hu : n < maxRowSupportBound n X.u) :
    treeNodeRank (GroupOrbitTreeRel unitriangularOpenSubgroup
        (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup))
        ⟨(unitriangularN2 n X - 1, equivClass (groupOrbitSeq unitriangularOpenSubgroup
          (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup)
          (unitriangularN2 n X - 1)) (QuotientGroup.mk X)),
          (isNonsingleton_unitriangular_iff n (unitriangularN2 n X - 1) X).mpr (by
            have := maxRowSupportBound_u_le_unitriangularN2 n X
            have := unitriangularN2_le_unitriangularN3 n X; omega)⟩ = Ordinal.omega0 := by
  have hwf := isWellFoundedTree_unitriangularQuotient n
  have hN2_eq : unitriangularN2 n X = maxRowSupportBound n X.u := max_eq_right hu.le
  let p := unitriangularN2 n X - 1
  have hp_lt : p < unitriangularN3 n X := by have := unitriangularN2_le_unitriangularN3 n X; omega
  let s : UTree n := ⟨(p, equivClass (USeq n p) (QuotientGroup.mk X)),
    (isNonsingleton_unitriangular_iff n p X).mpr hp_lt⟩
  change treeNodeRank (URel n) s = Ordinal.omega0; apply le_antisymm
  · rw [treeNodeRank_eq hwf s]; refine Ordinal.iSup_le fun ⟨t, hst⟩ ↦ ?_
    obtain ⟨X', _, ht3, hN2', -, _, ht_eq⟩ := unpack_unitriangular_rel (by omega) rfl hst
    have htr := treeNodeRank_unitriangular_ge_N2_eq n _ t.val.1 X' (by omega) ht3 rfl
    rw [← ht_eq] at htr; rw [htr, Order.succ_eq_add_one, ← Nat.cast_add_one]
    exact (Ordinal.natCast_lt_omega0 _).le
  · rw [Ordinal.omega0_le]; intro m
    let k := max (maxRowSupportBound n (X.u * X.v - X.x)) (unitriangularN2 n X + m + 1)
    let A : Unitriangular4 := ⟨0, singleEndZOmega p k, 0, 0, 0, 0⟩
    have hN2_AX : unitriangularN2 n (A * X) = unitriangularN2 n X := by
      simp [A, unitriangularN2_def]
    have huvx_AX : maxRowSupportBound n ((A * X).u * (A * X).v - (A * X).x) = k + 1 := by
      rw [show (A * X).u * (A * X).v - (A * X).x =
          (X.u * X.v - X.x) + X.u * singleEndZOmega p k by
        simp only [A, Unitriangular4.mul_u, Unitriangular4.mul_v, Unitriangular4.mul_x]
        noncomm_ring]
      exact maxRowSupportBound_add_mul_singleEndZOmega (hu := by omega) _ (le_max_left _ _)
    have := huvx_AX ▸ maxRowSupportBound_uv_sub_x_le_unitriangularN3 n (A * X)
    have ht_lt : unitriangularN2 n (A * X) < unitriangularN3 n (A * X) := by omega
    have hle_node := (treeNodeRank_lt_of_rel hwf (rel_mk_left_mul (n := n)
      (by omega : p < unitriangularN2 n (A * X)) single_v_mem_open hp_lt ht_lt)).le
    rw [treeNodeRank_unitriangular_N2_eq ht_lt] at hle_node
    exact le_trans (Nat.cast_le.mpr (by omega)) hle_node

private theorem treeNodeRank_unitriangular_lt_N2_eq {n : ℕ} (hn : 1 ≤ n) :
    ∀ (d p : ℕ) (X : Unitriangular4), n ≤ p → ∀ (hlt : p < unitriangularN2 n X),
      unitriangularN2 n X - p - 1 = d →
      treeNodeRank (URel n) ⟨(p, equivClass (USeq n p) (QuotientGroup.mk X)),
        (isNonsingleton_unitriangular_iff n p X).mpr
          (hlt.trans_le (unitriangularN2_le_unitriangularN3 n X))⟩ =
        Ordinal.omega0 + (d : Ordinal.{0}) := by
  have hwf := isWellFoundedTree_unitriangularQuotient n
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p X hp hlt hd
    let s : UTree n := ⟨(p, equivClass (USeq n p) (QuotientGroup.mk X)),
      (isNonsingleton_unitriangular_iff n p X).mpr
        (hlt.trans_le (unitriangularN2_le_unitriangularN3 n X))⟩
    change treeNodeRank (URel n) s = Ordinal.omega0 + (d : Ordinal.{0})
    have hu : n < maxRowSupportBound n X.u := by rw [unitriangularN2_def] at hlt; omega
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hp_eq : p = unitriangularN2 n X - 1 := by omega
      subst hp_eq; simpa using treeNodeRank_unitriangular_N2_pred_eq_omega0 hn hu
    · rw [treeNodeRank_eq hwf s]; apply le_antisymm
      · refine Ordinal.iSup_le fun ⟨t, hst⟩ ↦ ?_
        obtain ⟨X', _, ht3, hN2', -, _, ht_eq⟩ := unpack_unitriangular_rel hp rfl hst
        by_cases ht_lt2 : t.val.1 < unitriangularN2 n X'
        · have htr := ih (unitriangularN2 n X' - t.val.1 - 1) (by omega) t.val.1 X'
            (by omega) ht_lt2 rfl
          rw [← ht_eq] at htr; rw [htr, Order.succ_eq_add_one, add_assoc, ← Nat.cast_add_one]
          exact add_le_add_right (Nat.cast_le.mpr (by omega)) Ordinal.omega0
        · have htr := treeNodeRank_unitriangular_ge_N2_eq n _ t.val.1 X'
            (le_of_not_gt ht_lt2) ht3 rfl
          rw [← ht_eq] at htr; rw [htr, Order.succ_eq_add_one, ← Nat.cast_add_one]
          exact (Ordinal.natCast_lt_omega0 _).le.trans le_self_add
      · have hlt2 : p + 1 < unitriangularN2 n X := by omega
        have htr :=
          ih (d - 1) (Nat.sub_lt hd_pos Nat.one_pos) (p + 1) X (by omega) hlt2 (by omega)
        have hle := Ordinal.le_iSup (fun u : { u : UTree n // URel n s u } ↦
          Order.succ (treeNodeRank (URel n) u.1))
          ⟨_, rel_mk_succ (hlt.trans_le (unitriangularN2_le_unitriangularN3 n X))
            (hlt2.trans_le (unitriangularN2_le_unitriangularN3 n X))⟩
        rwa [htr, Order.succ_eq_add_one, add_assoc, ← Nat.cast_add_one,
          Nat.sub_add_cancel hd_pos] at hle

/-- If $n \ge 1$ and $n < R^n(X.u)$, the node rank at $n$ is $\omega + (N_2 - n - 1)$. -/
theorem treeNodeRank_unitriangular_n_eq_omega0_add {n : ℕ} (hn : 1 ≤ n) {X : Unitriangular4}
    (hu : n < maxRowSupportBound n X.u) :
    treeNodeRank (GroupOrbitTreeRel unitriangularOpenSubgroup
        (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup))
        ⟨(n, equivClass (groupOrbitSeq unitriangularOpenSubgroup
          (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) n) (QuotientGroup.mk X)),
          (isNonsingleton_unitriangular_iff n n X).mpr (by
            have := maxRowSupportBound_u_le_unitriangularN2 n X
            have := unitriangularN2_le_unitriangularN3 n X; omega)⟩ =
      Ordinal.omega0 + ((unitriangularN2 n X - n - 1 : ℕ) : Ordinal.{0}) :=
  treeNodeRank_unitriangular_lt_N2_eq hn _ n X le_rfl
    (hu.trans_le (maxRowSupportBound_u_le_unitriangularN2 n X)) rfl

/-- For $n \ge 1$ and any $X'$, the totalized node rank at level $n$ is $< \omega \cdot 2$. -/
theorem orbitTreeNodeRankOrZero_unitriangular_n_lt_omega0_mul_two {n : ℕ} (hn : 1 ≤ n)
    (X' : Unitriangular4) :
    orbitTreeNodeRankOrZero
        (groupOrbitSeq unitriangularOpenSubgroup
          (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup))
        n
        (equivClass (groupOrbitSeq unitriangularOpenSubgroup
          (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) n)
          (QuotientGroup.mk X')) <
      Ordinal.omega0 * 2 := by
  rw [omega0_mul_two_eq]; by_cases hu : n < maxRowSupportBound n X'.u
  · rw [orbitTreeNodeRankOrZero_of_isNonsingleton
        ((isNonsingleton_unitriangular_iff n n X').mpr (lt_N3_of_lt_u hu)),
      treeNodeRank_unitriangular_n_eq_omega0_add hn hu]
    exact (isNormal_add_right Ordinal.omega0).strictMono (Ordinal.natCast_lt_omega0 _)
  · have hN2_eq : unitriangularN2 n X' = n := max_eq_left (le_of_not_gt hu)
    by_cases hlt3 : n < unitriangularN3 n X'
    · rw [orbitTreeNodeRankOrZero_of_isNonsingleton
          ((isNonsingleton_unitriangular_iff n n X').mpr hlt3),
        treeNodeRank_unitriangular_ge_N2_eq n _ n X' hN2_eq.le hlt3 rfl]
      exact (Ordinal.natCast_lt_omega0 _).trans_le le_self_add
    · rw [orbitTreeNodeRankOrZero_of_not_isNonsingleton
          (fun hns ↦ hlt3 ((isNonsingleton_unitriangular_iff n n X').mp hns))]
      exact Ordinal.omega0_pos.trans_le le_self_add

/-- For $n \ge 1$, every nonsingleton node at level $\ge n$ has rank $< \omega \cdot 2$. -/
theorem treeNodeRank_unitriangular_ge_n_lt_omega0_mul_two {n : ℕ} (hn : 1 ≤ n)
    (t : GroupOrbitTree unitriangularOpenSubgroup
      (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup))
    (ht : n ≤ t.val.1) :
    treeNodeRank (GroupOrbitTreeRel unitriangularOpenSubgroup
      (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup)) t < Ordinal.omega0 * 2 := by
  have hwf := isWellFoundedTree_unitriangularQuotient n
  obtain ⟨q, hq⟩ := t.2.1; obtain ⟨X', rfl⟩ := QuotientGroup.mk_surjective q
  have hns_n := (isNonsingleton_unitriangular_iff n n X').mpr
    (ht.trans_lt ((isNonsingleton_unitriangular_iff n t.val.1 X').mp (hq ▸ t.2)))
  let u : UTree n := ⟨(n, equivClass (USeq n n) (QuotientGroup.mk X')), hns_n⟩
  have hle_u : treeNodeRank (URel n) t ≤ treeNodeRank (URel n) u := by
    rcases eq_or_lt_of_le ht with h_eq | h_lt
    · have htu : t = u := Subtype.ext (Prod.ext h_eq.symm (by rw [hq, ← h_eq])); rw [htu]
    · exact (treeNodeRank_lt_of_rel hwf ⟨h_lt, by
        rw [hq]; exact equivClass_mono
          (antitone_groupOrbitSeq antitone_unitriangularOpenSubgroup (UQuot n) ht) _⟩).le
  have hor := orbitTreeNodeRankOrZero_unitriangular_n_lt_omega0_mul_two hn X'
  rw [orbitTreeNodeRankOrZero_of_isNonsingleton hns_n] at hor; exact hle_u.trans_lt hor

/-- For $n \ge 1$ and any $X : U$, the node rank at level $n - 1$ equals $\omega \cdot 2$. -/
theorem treeNodeRank_unitriangular_pred_eq_omega0_mul_two {n : ℕ} (hn : 1 ≤ n)
    (X : Unitriangular4) :
    treeNodeRank (GroupOrbitTreeRel unitriangularOpenSubgroup
        (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup))
        ⟨(n - 1, equivClass (groupOrbitSeq unitriangularOpenSubgroup
          (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup) (n - 1))
          (QuotientGroup.mk X)),
          (isNonsingleton_unitriangular_iff n (n - 1) X).mpr (by
            have := le_unitriangularN2 n X
            have := unitriangularN2_le_unitriangularN3 n X; omega)⟩ =
      Ordinal.omega0 * 2 := by
  have hwf := isWellFoundedTree_unitriangularQuotient n; have hlt3 := pred_lt_N3 hn X
  let s : UTree n := ⟨(n - 1, equivClass (USeq n (n - 1)) (QuotientGroup.mk X)),
    (isNonsingleton_unitriangular_iff n (n - 1) X).mpr hlt3⟩
  change treeNodeRank (URel n) s = Ordinal.omega0 * 2
  have hlim : Order.IsSuccLimit (Ordinal.omega0 * (2 : Ordinal.{0})) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (by norm_num)
  apply le_antisymm
  · rw [treeNodeRank_eq hwf s]; refine Ordinal.iSup_le fun ⟨t, hst⟩ ↦ ?_
    have hst1 : n - 1 < t.val.1 := hst.1
    exact (hlim.succ_lt (treeNodeRank_unitriangular_ge_n_lt_omega0_mul_two hn t (by omega))).le
  · rw [omega0_mul_two_eq]; by_contra hlt_opp; rw [not_le] at hlt_opp
    obtain ⟨r, hr_lt, hr_le⟩ := (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).mp hlt_opp
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hr_lt
    let k := max (maxRowSupportBound n X.u) (n + m + 1)
    let A : Unitriangular4 := ⟨singleEndZOmega (n - 1) k, 0, 0, 0, 0, 0⟩
    have hRu_AX : maxRowSupportBound n (A * X).u = k + 1 := by
      simp only [A, Unitriangular4.mul_u]
      exact maxRowSupportBound_singleEndZOmega_add (by omega) X.u (le_max_left _ _)
    have hN2_AX : unitriangularN2 n (A * X) = k + 1 := by
      rw [unitriangularN2_def, hRu_AX]; exact max_eq_right (by omega)
    have hlt_n_u : n < maxRowSupportBound n (A * X).u := by omega
    have hlt_node := treeNodeRank_lt_of_rel hwf (rel_mk_left_mul (n := n) (by omega : n - 1 < n)
      single_u_mem_open hlt3 (lt_N3_of_lt_u hlt_n_u))
    rw [treeNodeRank_unitriangular_n_eq_omega0_add hn hlt_n_u, hN2_AX] at hlt_node
    have hcontr := ((add_le_add_right (Nat.cast_le.mpr (by omega : m + 1 ≤ k + 1 - n - 1))
      Ordinal.omega0).trans_lt hlt_node).trans_le hr_le
    rw [add_lt_add_iff_left, Nat.cast_lt] at hcontr; omega

/-- At $n = 0$, the quotient $U / U_0$ is trivial so its orbit tree has rank $0$. -/
theorem treeRank_unitriangularQuotient_zero :
    treeRank (GroupOrbitTreeRel unitriangularOpenSubgroup
      (Unitriangular4 ⧸ (unitriangularOpenSubgroup 0).toSubgroup)) = 0 := by
  rw [treeRank_eq_zero_iff (isWellFoundedTree_unitriangularQuotient 0)]
  refine ⟨fun s ↦ ?_⟩; obtain ⟨q₁, _, q₂, _, hne⟩ := s.2.2
  obtain ⟨X₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨X₂, rfl⟩ := QuotientGroup.mk_surjective q₂; exact hne (QuotientGroup.eq.mpr (by simp))

private theorem treeNodeRank_unitriangular_level_eq {n k : ℕ} (hn : 1 ≤ n)
    (hk : k = n - 1) {s : UTree n} (hs : s ∈ treeLevel (URel n) k) :
    treeNodeRank (URel n) s = Ordinal.omega0 * 2 := by
  subst hk
  have hs_fst : s.val.1 = n - 1 := (treeLength_orbitTreeRel
    (antitone_groupOrbitSeq antitone_unitriangularOpenSubgroup (UQuot n)) s).symm.trans
    (mem_treeLevel_iff.mp hs)
  obtain ⟨q, hq⟩ := s.2.1; obtain ⟨X, rfl⟩ := QuotientGroup.mk_surjective q
  have hs_eq : s = ⟨(n - 1, equivClass (USeq n (n - 1)) (QuotientGroup.mk X)),
      (isNonsingleton_unitriangular_iff n (n - 1) X).mpr (pred_lt_N3 hn X)⟩ :=
    Subtype.ext (Prod.ext hs_fst (by rw [hq, hs_fst]))
  rw [hs_eq]; exact treeNodeRank_unitriangular_pred_eq_omega0_mul_two hn X

/-- For every $n \ge 1$, the orbit tree on $U / U_n$ has rank $\omega \cdot 2 + n$. -/
theorem treeRank_unitriangularQuotient_eq {n : ℕ} (hn : 1 ≤ n) :
    treeRank (GroupOrbitTreeRel unitriangularOpenSubgroup
      (Unitriangular4 ⧸ (unitriangularOpenSubgroup n).toSubgroup)) =
      Ordinal.omega0 * 2 + (n : Ordinal.{0}) := by
  have hr := isTree_groupOrbitTreeRel antitone_unitriangularOpenSubgroup (UQuot n)
  have hwf := isWellFoundedTree_unitriangularQuotient n; apply le_antisymm
  · rw [hr.treeRank_eq_iSup_level_zero hwf]; refine Ordinal.iSup_le fun ⟨s, hs0⟩ ↦ ?_
    rcases eq_or_lt_of_le hn with rfl | hn1
    · rw [treeNodeRank_unitriangular_level_eq le_rfl rfl hs0, Order.succ_eq_add_one, Nat.cast_one]
    · have hstep := hr.treeNodeRank_le_iSup_level_add hwf hs0 (show 0 < n - 1 by omega)
      have hsup_le : (⨆ t : treeLevel (URel n) (n - 1),
            Order.succ (treeNodeRank (URel n) t.1)) ≤ Ordinal.omega0 * 2 + 1 :=
        Ordinal.iSup_le fun ⟨_, ht⟩ ↦ by
          rw [treeNodeRank_unitriangular_level_eq hn rfl ht, Order.succ_eq_add_one]
      have hdiff : (1 : Ordinal.{0}) + ((n - 1 - 0 - 1 : ℕ) : Ordinal.{0}) =
          ((n - 1 : ℕ) : Ordinal.{0}) := by
        exact_mod_cast (by omega : 1 + (n - 1 - 0 - 1) = n - 1)
      have hle_n1 := (hstep.trans (add_le_add_left hsup_le _)).trans_eq (by rw [add_assoc, hdiff])
      rw [Order.succ_eq_add_one]; exact (add_le_add_left hle_n1 1).trans_eq
        (by rw [add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel hn])
  · let s₀ : UTree n := ⟨(n - 1, equivClass (USeq n (n - 1)) (QuotientGroup.mk 1)),
      (isNonsingleton_unitriangular_iff n (n - 1) 1).mpr (pred_lt_N3 hn 1)⟩
    have hlt := treeNodeRank_add_treeLength_lt_treeRank hr hwf s₀
    rw [treeNodeRank_unitriangular_pred_eq_omega0_mul_two hn 1, treeLength_orbitTreeRel
      (antitone_groupOrbitSeq antitone_unitriangularOpenSubgroup (UQuot n)) s₀] at hlt
    have hle := Order.succ_le_of_lt hlt
    rwa [Order.succ_eq_add_one, add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel hn] at hle

/-- `Unitriangular4` is a CLI non-archimedean Polish group. -/
theorem isCLIGroup_unitriangular4 : IsCLIGroup Unitriangular4 := by
  rw [isCLIGroup_iff_isWellFoundedTree_canonCosetSpace isDGNB_unitriangularOpenSubgroup,
    isWellFoundedTree_canonCosetSpace_iff]; exact isWellFoundedTree_unitriangularQuotient

/-- The basis `unitriangularOpenSubgroup` has rank $\omega \cdot 3$. -/
theorem dgnbRank_unitriangularOpenSubgroup :
    dgnbRank unitriangularOpenSubgroup = Ordinal.omega0 * 3 := by
  have hwfC := isCLIGroup_unitriangular4.isWellFoundedTree_groupOrbitTreeRel
    isDGNB_unitriangularOpenSubgroup (X := CanonCosetSpace unitriangularOpenSubgroup)
  rw [dgnbRank_eq_iSup hwfC]
  have h3_eq : Ordinal.omega0 * (3 : Ordinal.{0}) = Ordinal.omega0 * 2 + Ordinal.omega0 := by
    rw [show (3 : Ordinal.{0}) = Order.succ 2 by rw [Order.succ_eq_add_one]; norm_num,
      Ordinal.mul_succ]
  apply le_antisymm
  · refine Ordinal.iSup_le fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [treeRank_unitriangularQuotient_zero]; exact zero_le
    · rw [treeRank_unitriangularQuotient_eq hn, h3_eq]
      exact add_le_add_right (Ordinal.natCast_lt_omega0 n).le _
  · rw [h3_eq]; by_contra hlt_opp; rw [not_le] at hlt_opp
    obtain ⟨r, hr_lt, hr_le⟩ := (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).mp hlt_opp
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hr_lt
    have hle_m1 := treeRank_unitriangularQuotient_eq (Nat.succ_pos m) ▸
      Ordinal.le_iSup (fun n : ℕ ↦ treeRank (URel n)) (m + 1)
    have hcontr := hle_m1.trans hr_le; rw [add_le_add_iff_left, Nat.cast_le] at hcontr; omega

/-- `cliRank Unitriangular4 = 3`. -/
theorem cliRank_unitriangular4 : cliRank Unitriangular4 = 3 := by
  rw [cliRank_eq_div_of_isDGNB isDGNB_unitriangularOpenSubgroup,
    dgnbRank_unitriangularOpenSubgroup, Ordinal.mul_div_cancel 3 Ordinal.omega0_ne_zero]

/-- `Unitriangular4` is $3$-CLI. -/
theorem isAlphaCLI_unitriangular4 : IsAlphaCLI Unitriangular4 3 :=
  ⟨isCLIGroup_unitriangular4, unitriangularOpenSubgroup, isDGNB_unitriangularOpenSubgroup,
    dgnbRank_unitriangularOpenSubgroup.le⟩

/-- `Unitriangular4` is proper $3$-CLI. -/
theorem isProperAlphaCLI_unitriangular4 : IsProperAlphaCLI Unitriangular4 3 := by
  refine ⟨isAlphaCLI_unitriangular4, fun β hβ hL ↦ ?_⟩
  rw [isLAlphaCLI_iff_cliRank_le, cliRank_unitriangular4] at hL; exact (not_le_of_gt hβ) hL.2

end OrbitTreeRankComputation

/-! ### 4. Repaired Normal Subgroup $N$, Theorem 5.3 / 1.3, and Refutations -/

section Theorem5_3AndRefutations

/-- Closed normal abelian subgroup $N = \{X \in U \mid u = 0 \land v = 0 \land w = 0\}$. -/
def unitriangularNormalSubgroup : Subgroup Unitriangular4 where
  carrier := { X : Unitriangular4 | X.u = 0 ∧ X.v = 0 ∧ X.w = 0 }
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' {A X} hA hX :=
    ⟨by simp [hA.1, hX.1], by simp [hA.2.1, hX.2.1], by simp [hA.2.2, hX.2.2]⟩
  inv_mem' {X} hX := ⟨by simp [hX.1], by simp [hX.2.1], by simp [hX.2.2]⟩

theorem unitriangularNormalSubgroup_def :
    (unitriangularNormalSubgroup : Set Unitriangular4) =
      { X : Unitriangular4 | X.u = 0 ∧ X.v = 0 ∧ X.w = 0 } := by rfl
@[simp, grind =] theorem mem_unitriangularNormalSubgroup_iff {X : Unitriangular4} :
    X ∈ unitriangularNormalSubgroup ↔ X.u = 0 ∧ X.v = 0 ∧ X.w = 0 := by rfl

/-- `unitriangularNormalSubgroup` is closed in `Unitriangular4`. -/
theorem isClosed_unitriangularNormalSubgroup :
    IsClosed (unitriangularNormalSubgroup : Set Unitriangular4) :=
  (isClosed_eq continuous_unitriangular4_u continuous_const).inter
    ((isClosed_eq continuous_unitriangular4_v continuous_const).inter
      (isClosed_eq continuous_unitriangular4_w continuous_const))

/-- `unitriangularNormalSubgroup` is normal in `Unitriangular4`. -/
instance instNormalUnitriangularNormalSubgroup : unitriangularNormalSubgroup.Normal where
  conj_mem X hX g := by
    rw [mem_unitriangularNormalSubgroup_iff] at hX ⊢
    exact ⟨by simp [hX.1], by simp [hX.2.1], by simp [hX.2.2]⟩

/-- Multiplication on `unitriangularNormalSubgroup` is commutative. -/
theorem unitriangularNormalSubgroup_mul_comm (a b : unitriangularNormalSubgroup) :
    a * b = b * a := by
  apply Subtype.ext; ext : 1 <;>
    simp [a.2.1, a.2.2.1, a.2.2.2, b.2.1, b.2.2.1, b.2.2.2, add_comm]

/-- `unitriangularNormalSubgroup` is commutative. -/
theorem isMulCommutative_unitriangularNormalSubgroup :
    IsMulCommutative unitriangularNormalSubgroup := ⟨⟨unitriangularNormalSubgroup_mul_comm⟩⟩

/-- Topological group isomorphism identifying `unitriangularNormalSubgroup` with
`Multiplicative (TopologicalAddEndZOmega × (ℕ → ℤ) × (ℕ → ℤ))`. -/
def unitriangularNormalSubgroupEquiv :
    unitriangularNormalSubgroup ≃ₜ*
      Multiplicative (TopologicalAddEndZOmega × (ℕ → ℤ) × (ℕ → ℤ)) where
  toFun a := Multiplicative.ofAdd (a.1.x, a.1.y, a.1.z)
  invFun m := ⟨⟨0, 0, 0, m.toAdd.1, m.toAdd.2.1, m.toAdd.2.2⟩, rfl, rfl, rfl⟩
  left_inv a := by
    apply Subtype.ext; ext : 1 <;>
      first | exact a.2.1.symm | exact a.2.2.1.symm | exact a.2.2.2.symm | rfl
  right_inv _ := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective; ext : 1 <;> simp [a.2.1, a.2.2.1, b.2.2.2]
  continuous_toFun := continuous_ofAdd.comp
    ((continuous_unitriangular4_x.comp continuous_subtype_val).prodMk
      ((continuous_unitriangular4_y.comp continuous_subtype_val).prodMk
        (continuous_unitriangular4_z.comp continuous_subtype_val)))
  continuous_invFun := Continuous.subtype_mk ((continuous_unitriangular4_iff
    (fun m : Multiplicative (TopologicalAddEndZOmega × (ℕ → ℤ) × (ℕ → ℤ)) ↦
      ⟨0, 0, 0, m.toAdd.1, m.toAdd.2.1, m.toAdd.2.2⟩)).mpr
    ⟨continuous_const, continuous_const, continuous_const, continuous_fst.comp continuous_toAdd,
      continuous_fst.comp (continuous_snd.comp continuous_toAdd),
      continuous_snd.comp (continuous_snd.comp continuous_toAdd)⟩) _

private theorem isAlphaCLI_one_of_equiv_add {H M : Type} [Group H] [TopologicalSpace H]
    [PolishSpace H] [NonarchimedeanGroup H] [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] (e : H ≃ₜ* Multiplicative M) :
    IsAlphaCLI H 1 ∧ cliRank H ≤ 1 := by
  have _ : PolishSpace (Multiplicative M) := e.symm.toHomeomorph.isClosedEmbedding.polishSpace
  have _ : NonarchimedeanGroup (Multiplicative M) :=
    nonarchimedeanGroup_of_continuousMulEquiv e.symm
  have h1 := (isAlphaCLI_iff_of_continuousMulEquiv e 1).mpr
    (isAlphaCLI_one_of_commGroup (Multiplicative M))
  exact ⟨h1, ((isLAlphaCLI_iff_cliRank_le 1).mp h1.isLAlphaCLI).2⟩

private theorem unitriangularNormalSubgroup_one_cli :
    IsAlphaCLI unitriangularNormalSubgroup 1 ∧ cliRank unitriangularNormalSubgroup ≤ 1 := by
  have _ := isClosed_unitriangularNormalSubgroup.polishSpace
  have _ : NonarchimedeanGroup unitriangularNormalSubgroup :=
    ⟨fun _ hU ↦ let ⟨_, hn⟩ := (isDGNB_unitriangularOpenSubgroup.comap_subgroup
      unitriangularNormalSubgroup).exists_subset hU; ⟨_, hn⟩⟩
  exact isAlphaCLI_one_of_equiv_add unitriangularNormalSubgroupEquiv

/-- `unitriangularNormalSubgroup` is $1$-CLI. -/
theorem isAlphaCLI_one_unitriangularNormalSubgroup :
    IsAlphaCLI unitriangularNormalSubgroup 1 := unitriangularNormalSubgroup_one_cli.1

/-- `unitriangularNormalSubgroup` has `cliRank ≤ 1`. -/
theorem cliRank_unitriangularNormalSubgroup_le_one :
    cliRank unitriangularNormalSubgroup ≤ 1 := unitriangularNormalSubgroup_one_cli.2

private def unitriangularQuotientHom :
    Unitriangular4 →* Multiplicative (TopologicalAddEndZOmega × TopologicalAddEndZOmega × (ℕ → ℤ))
where
  toFun X := Multiplicative.ofAdd (X.u, X.v, X.w)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem ker_unitriangularQuotientHom :
    unitriangularQuotientHom.ker = unitriangularNormalSubgroup := by
  ext X; simp [unitriangularQuotientHom, Prod.ext_iff]

/-- Topological group isomorphism identifying `Unitriangular4 ⧸ unitriangularNormalSubgroup`
with `Multiplicative (TopologicalAddEndZOmega × TopologicalAddEndZOmega × (ℕ → ℤ))`. -/
noncomputable def unitriangularQuotientEquiv :
    (Unitriangular4 ⧸ unitriangularNormalSubgroup) ≃ₜ*
      Multiplicative (TopologicalAddEndZOmega × TopologicalAddEndZOmega × (ℕ → ℤ)) := by
  let eKer := QuotientGroup.quotientKerEquivOfSurjective unitriangularQuotientHom fun m ↦
    ⟨⟨m.toAdd.1, m.toAdd.2.1, m.toAdd.2.2, 0, 0, 0⟩, rfl⟩
  let eMul := (QuotientGroup.quotientMulEquivOfEq ker_unitriangularQuotientHom.symm).trans eKer
  have hcont_hom : Continuous unitriangularQuotientHom :=
    continuous_ofAdd.comp (continuous_unitriangular4_u.prodMk
      (continuous_unitriangular4_v.prodMk continuous_unitriangular4_w))
  have hcomp : (⇑eMul ∘ QuotientGroup.mk) = ⇑unitriangularQuotientHom := by ext X <;> rfl
  have heq_symm : (eMul.symm : Multiplicative _ → Unitriangular4 ⧸ unitriangularNormalSubgroup) =
      fun m ↦ QuotientGroup.mk ⟨m.toAdd.1, m.toAdd.2.1, m.toAdd.2.2, 0, 0, 0⟩ := by
    funext m; apply eMul.injective; simp only [MulEquiv.apply_symm_apply]; rfl
  have hcont_inv : Continuous eMul.symm := by
    rw [heq_symm]; exact QuotientGroup.continuous_mk.comp ((continuous_unitriangular4_iff _).mpr
      ⟨continuous_fst.comp continuous_toAdd,
        continuous_fst.comp (continuous_snd.comp continuous_toAdd),
        continuous_snd.comp (continuous_snd.comp continuous_toAdd),
        continuous_const, continuous_const, continuous_const⟩)
  exact { eMul with
    continuous_toFun :=
      (QuotientGroup.isQuotientMap_mk unitriangularNormalSubgroup).continuous_iff.mpr
        (hcomp ▸ hcont_hom)
    continuous_invFun := hcont_inv }

/-- Multiplication on `Unitriangular4 ⧸ unitriangularNormalSubgroup` is commutative. -/
theorem unitriangularQuotient_mul_comm
    (q₁ q₂ : Unitriangular4 ⧸ unitriangularNormalSubgroup) : q₁ * q₂ = q₂ * q₁ :=
  unitriangularQuotientEquiv.injective (by simp [mul_comm])

/-- `Unitriangular4 ⧸ unitriangularNormalSubgroup` is commutative. -/
theorem isMulCommutative_unitriangularQuotient :
    IsMulCommutative (Unitriangular4 ⧸ unitriangularNormalSubgroup) :=
  ⟨⟨unitriangularQuotient_mul_comm⟩⟩

private theorem unitriangularQuotient_one_cli :
    IsAlphaCLI (Unitriangular4 ⧸ unitriangularNormalSubgroup) 1 ∧
      cliRank (Unitriangular4 ⧸ unitriangularNormalSubgroup) ≤ 1 := by
  have _ := polishSpace_quotientGroup_of_isClosed unitriangularNormalSubgroup
    isClosed_unitriangularNormalSubgroup
  have _ : NonarchimedeanGroup (Unitriangular4 ⧸ unitriangularNormalSubgroup) :=
    ⟨fun _ hU ↦ let ⟨_, hn⟩ := (isDGNB_unitriangularOpenSubgroup.map_quotient
      unitriangularNormalSubgroup).exists_subset hU; ⟨_, hn⟩⟩
  exact isAlphaCLI_one_of_equiv_add unitriangularQuotientEquiv

/-- `Unitriangular4 ⧸ unitriangularNormalSubgroup` is $1$-CLI. -/
theorem isAlphaCLI_one_unitriangularQuotient :
    IsAlphaCLI (Unitriangular4 ⧸ unitriangularNormalSubgroup) 1 := unitriangularQuotient_one_cli.1

/-- `Unitriangular4 ⧸ unitriangularNormalSubgroup` has `cliRank ≤ 1`. -/
theorem cliRank_unitriangularQuotient_le_one :
    cliRank (Unitriangular4 ⧸ unitriangularNormalSubgroup) ≤ 1 := unitriangularQuotient_one_cli.2

/-- There exists a proper $3$-CLI non-archimedean Polish group $U$ containing a closed normal
subgroup $N$ such that both $N$ and $U / N$ are abelian and $1$-CLI. -/
theorem exists_proper_three_cli_abelian_extension :
    ∃ (U : Type 0) (_ : Group U) (_ : TopologicalSpace U)
      (_ : PolishSpace U) (_ : NonarchimedeanGroup U)
      (N : Subgroup U) (_ : N.Normal),
      IsClosed (N : Set U) ∧ IsProperAlphaCLI U 3 ∧
      IsMulCommutative N ∧ IsAlphaCLI N 1 ∧
      IsMulCommutative (U ⧸ N) ∧ IsAlphaCLI (U ⧸ N) 1 :=
  ⟨Unitriangular4, inferInstance, inferInstance, inferInstance, inferInstance,
    unitriangularNormalSubgroup, inferInstance, isClosed_unitriangularNormalSubgroup,
    isProperAlphaCLI_unitriangular4, isMulCommutative_unitriangularNormalSubgroup,
    isAlphaCLI_one_unitriangularNormalSubgroup, isMulCommutative_unitriangularQuotient,
    isAlphaCLI_one_unitriangularQuotient⟩

/-- Refutation of `DingWangProblem.{0}` via `Unitriangular4` and `unitriangularNormalSubgroup`. -/
theorem not_dingWangProblem : ¬ DingWangProblem.{0} := by
  intro hDW; rw [dingWangProblem_def] at hDW
  have h1_lt : (1 : Ordinal.{0}) < Ordinal.omega 1 :=
    (by simp : (1 : Ordinal.{0}) < Ordinal.omega0).trans
      (Ordinal.omega_zero ▸ Ordinal.omega_strictMono zero_lt_one)
  have hCLI2 : IsAlphaCLI Unitriangular4 (1 + 1) :=
    hDW Unitriangular4 unitriangularNormalSubgroup isClosed_unitriangularNormalSubgroup
      1 1 h1_lt h1_lt isAlphaCLI_one_unitriangularNormalSubgroup
      isAlphaCLI_one_unitriangularQuotient
  have h2_lt_3 : (1 + 1 : Ordinal.{0}) < 3 := by exact_mod_cast (by decide : 1 + 1 < 3)
  exact isProperAlphaCLI_unitriangular4.2 (1 + 1) h2_lt_3 hCLI2.isLAlphaCLI

/-- Refutation of `AllisonPanagiotopoulosProblem.{0}` via `not_dingWangProblem`. -/
theorem not_allisonPanagiotopoulosProblem : ¬ AllisonPanagiotopoulosProblem.{0} :=
  fun hAP ↦ not_dingWangProblem (allisonPanagiotopoulosProblem_imp_dingWangProblem hAP)

/-- `cliRank` is not subadditive for `Unitriangular4` modulo `unitriangularNormalSubgroup`. -/
theorem not_cliRank_subadditive_unitriangular4 :
    ¬ (cliRank Unitriangular4 ≤
      cliRank unitriangularNormalSubgroup +
        cliRank (Unitriangular4 ⧸ unitriangularNormalSubgroup)) := by
  intro hle
  have hsum : cliRank unitriangularNormalSubgroup +
      cliRank (Unitriangular4 ⧸ unitriangularNormalSubgroup) ≤ 2 :=
    (add_le_add cliRank_unitriangularNormalSubgroup_le_one
      cliRank_unitriangularQuotient_le_one).trans_eq (by norm_num)
  have h2_lt_3 : (2 : Ordinal.{0}) < 3 := by exact_mod_cast (by decide : 2 < 3)
  exact (not_le_of_gt h2_lt_3) ((cliRank_unitriangular4 ▸ hle).trans hsum)

end Theorem5_3AndRefutations

/-! ### 5. Errata #2: Literal Line-2030 $d \in G$ Under the Diagonal Embedding -/

section Errata2Counterexample

/-- Diagonal additive embedding `diagEndZOmega : (ℕ → ℤ) →+ TopologicalAddEndZOmega`. -/
def diagEndZOmega : (ℕ → ℤ) →+ TopologicalAddEndZOmega where
  toFun d :=
    { toContinuousAddMonoidHom :=
        { toFun := fun x i ↦ d i * x i
          map_zero' := by ext i; simp
          map_add' := fun x y ↦ by ext i; simp [mul_add]
          continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i) } }
  map_zero' := by ext x i; change (0 : ℤ) * x i = 0; exact zero_mul _
  map_add' d₁ d₂ := by ext x i; exact add_mul (d₁ i) (d₂ i) (x i)
theorem diagEndZOmega_def (d : ℕ → ℤ) (x : ℕ → ℤ) (i : ℕ) :
    diagEndZOmega d x i = d i * x i := by rfl
@[simp] theorem diagEndZOmega_apply (d : ℕ → ℤ) (x : ℕ → ℤ) (i : ℕ) :
    diagEndZOmega d x i = d i * x i := by rfl
@[simp] theorem endMatrixEntry_diagEndZOmega (d : ℕ → ℤ) (i j : ℕ) :
    endMatrixEntry (diagEndZOmega d) i j = if i = j then d i else 0 := by
  rw [endMatrixEntry_def, diagEndZOmega_apply, zOmegaBasisVec_apply]; split_ifs <;> simp

/-- `diagEndZOmega` is injective. -/
theorem diagEndZOmega_injective : Function.Injective diagEndZOmega := by
  intro d₁ d₂ h; ext i; simpa using congrArg (fun a ↦ endMatrixEntry a i i) h

/-- `diagEndZOmega` is continuous. -/
theorem continuous_diagEndZOmega : Continuous diagEndZOmega := by
  rw [continuous_iff_continuousAt]; intro d₀
  rw [ContinuousAt, (hasBasis_nhds_zOmegaAddSubgroup d₀).tendsto_iff
    (hasBasis_nhds_topologicalAddEndZOmega (diagEndZOmega d₀))]
  intro m _; refine ⟨m, trivial, fun d hd ↦ ?_⟩
  rw [Set.mem_ofPred, mem_zOmegaAddSubgroup_iff] at hd
  rw [Set.mem_ofPred, mem_endZOmegaAddSubgroup_iff]
  intro i hi x; have heq : d i = d₀ i := sub_eq_zero.mp (hd i hi)
  simp only [TopologicalAddEndZOmega.sub_apply, Pi.sub_apply, diagEndZOmega_apply, heq,
    _root_.sub_self]

theorem mem_range_diagEndZOmega_iff {a : TopologicalAddEndZOmega} :
    a ∈ diagEndZOmega.range ↔ ∀ i j : ℕ, i ≠ j → endMatrixEntry a i j = 0 := by
  constructor
  · rintro ⟨d, rfl⟩ i j hij; simp [hij]
  · intro hall
    refine ⟨fun i ↦ endMatrixEntry a i i, TopologicalAddEndZOmega.ext_endMatrixEntry fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hall i j hij]

/-- The range of `diagEndZOmega` is closed in `TopologicalAddEndZOmega`. -/
theorem isClosed_range_diagEndZOmega :
    IsClosed (diagEndZOmega.range : Set TopologicalAddEndZOmega) := by
  rw [show (diagEndZOmega.range : Set TopologicalAddEndZOmega) =
      ⋂ p : { p : ℕ × ℕ // p.1 ≠ p.2 },
        { a : TopologicalAddEndZOmega | endMatrixEntry a p.1.1 p.1.2 = 0 } by
    ext a; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
    exact mem_range_diagEndZOmega_iff]
  refine isClosed_iInter fun p ↦ isClosed_singleton.preimage ?_; simp_rw [endMatrixEntry_def]
  exact (continuous_apply p.1.1).comp
    (continuous_eval_topologicalAddEndZOmega.comp (continuous_id.prodMk continuous_const))

/-- Subgroup requiring $u = v = w = 0$ and $x$ in the range of `diagEndZOmega`. -/
def unitriangularDiagNormalSubgroup : Subgroup Unitriangular4 where
  carrier := { X : Unitriangular4 | X.u = 0 ∧ X.v = 0 ∧ X.w = 0 ∧ X.x ∈ diagEndZOmega.range }
  one_mem' := ⟨rfl, rfl, rfl, diagEndZOmega.range.zero_mem⟩
  mul_mem' {A X} hA hX := ⟨by simp [hA.1, hX.1], by simp [hA.2.1, hX.2.1],
    by simp [hA.2.2.1, hX.2.2.1],
    by simpa [Unitriangular4.mul_x, hA.1] using diagEndZOmega.range.add_mem hA.2.2.2 hX.2.2.2⟩
  inv_mem' {X} hX := ⟨by simp [hX.1], by simp [hX.2.1], by simp [hX.2.2.1],
    by simpa [Unitriangular4.inv_x, hX.1] using diagEndZOmega.range.neg_mem hX.2.2.2⟩

theorem unitriangularDiagNormalSubgroup_def :
    (unitriangularDiagNormalSubgroup : Set Unitriangular4) =
      { X : Unitriangular4 | X.u = 0 ∧ X.v = 0 ∧ X.w = 0 ∧ X.x ∈ diagEndZOmega.range } := by rfl
@[simp, grind =] theorem mem_unitriangularDiagNormalSubgroup_iff {X : Unitriangular4} :
    X ∈ unitriangularDiagNormalSubgroup ↔
      X.u = 0 ∧ X.v = 0 ∧ X.w = 0 ∧ X.x ∈ diagEndZOmega.range := by rfl

/-- `unitriangularDiagNormalSubgroup` is closed in `Unitriangular4`. -/
theorem isClosed_unitriangularDiagNormalSubgroup :
    IsClosed (unitriangularDiagNormalSubgroup : Set Unitriangular4) :=
  (isClosed_eq continuous_unitriangular4_u continuous_const).inter
    ((isClosed_eq continuous_unitriangular4_v continuous_const).inter
      ((isClosed_eq continuous_unitriangular4_w continuous_const).inter
        (isClosed_range_diagEndZOmega.preimage continuous_unitriangular4_x)))

/-- `unitriangularDiagNormalSubgroup` is normal in `Unitriangular4`. -/
instance instNormalUnitriangularDiagNormalSubgroup : unitriangularDiagNormalSubgroup.Normal where
  conj_mem X hX g := by
    rw [mem_unitriangularDiagNormalSubgroup_iff] at hX ⊢
    refine ⟨by simp [hX.1], by simp [hX.2.1], by simp [hX.2.2.1], ?_⟩
    rw [show (g * X * g⁻¹).x = X.x by
      simp only [Unitriangular4.mul_u, Unitriangular4.mul_x, Unitriangular4.inv_v,
        Unitriangular4.inv_x, hX.1, hX.2.1, add_zero, mul_zero]; noncomm_ring]
    exact hX.2.2.2

/-- Multiplication on `unitriangularDiagNormalSubgroup` is commutative. -/
theorem unitriangularDiagNormalSubgroup_mul_comm (a b : unitriangularDiagNormalSubgroup) :
    a * b = b * a :=
  Subtype.ext (by
    simpa using congrArg Subtype.val (unitriangularNormalSubgroup_mul_comm
      ⟨a, a.2.1, a.2.2.1, a.2.2.2.1⟩ ⟨b, b.2.1, b.2.2.1, b.2.2.2.1⟩))

/-- `unitriangularDiagNormalSubgroup` is commutative. -/
theorem isMulCommutative_unitriangularDiagNormalSubgroup :
    IsMulCommutative unitriangularDiagNormalSubgroup :=
  ⟨⟨unitriangularDiagNormalSubgroup_mul_comm⟩⟩

/-- `Unitriangular4 ⧸ unitriangularDiagNormalSubgroup` is non-abelian. -/
theorem exists_noncomm_quotient_unitriangularDiagNormalSubgroup :
    ∃ q₁ q₂ : Unitriangular4 ⧸ unitriangularDiagNormalSubgroup, q₁ * q₂ ≠ q₂ * q₁ := by
  let A₁ : Unitriangular4 := ⟨singleEndZOmega 0 1, 0, 0, 0, 0, 0⟩
  let A₂ : Unitriangular4 := ⟨0, 1, 0, 0, 0, 0⟩
  refine ⟨QuotientGroup.mk A₁, QuotientGroup.mk A₂, fun heq ↦ ?_⟩
  have hx_mem := (mem_unitriangularDiagNormalSubgroup_iff.mp
    (QuotientGroup.eq.mp heq.symm)).2.2.2
  rw [show ((A₂ * A₁)⁻¹ * (A₁ * A₂)).x = singleEndZOmega 0 1 by
    rw [Unitriangular4.inv_mul_x]; simp [A₁, A₂], mem_range_diagEndZOmega_iff] at hx_mem
  have h01 := hx_mem 0 1 (by omega); simp at h01

/-- `Unitriangular4 ⧸ unitriangularDiagNormalSubgroup` is not commutative. -/
theorem not_isMulCommutative_unitriangularDiagQuotient :
    ¬ IsMulCommutative (Unitriangular4 ⧸ unitriangularDiagNormalSubgroup) := fun hcomm ↦
  let ⟨_, _, hne⟩ := exists_noncomm_quotient_unitriangularDiagNormalSubgroup
  hne (hcomm.is_comm.comm _ _)

end Errata2Counterexample

end Papers.arxiv_2605_24379
