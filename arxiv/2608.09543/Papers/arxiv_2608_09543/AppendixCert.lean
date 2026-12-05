module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Khazaei, "Separating Abelian and
   Homomorphic Entropy Cones", arXiv:2608.09543 (v1), https://arxiv.org/abs/2608.09543v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09543.WitnessGroup
public import Papers.arxiv_2608_09543.BinaryIntersection

/-!
# Finite Certificate Verification (Appendix A and Proposition `prop:certificate`)

This module verifies all finite subgroup claims in Section 4.2 and Appendix A
(`app:finite-certificate`, `prop:certificate`, `eq:collision`, `eq:collision-basis`) of Shahram
Khazaei, *Separating Abelian and Homomorphic Entropy Cones* (`arXiv:2608.09543v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Main declarations:
- `bx1Rep`..`by4Rep`, `na23Rep`, `nx1Rep`..`ndRep`, `rRep`, `lRep`, `rInterLRep`, `y1234Rep`:
  certified `NormalRep` descriptions matching the `WitnessG` subgroups.
- `bx4_inf_by4_le_na23`: `B_{x_4} ⊓ B_{y_4} ≤ N_{a_{23}}` (`eq:collision`).
- `eWitness_mem_nd`, `eWitness_mem_ny4`, `eWitness_mem_r`: algebraic relation-graph proof of
  `e = g_2 g_4 g_6 ∈ N_d ⊓ N_{y_4}` (Appendix A, Part B).
- `eWitness_not_mem_nx1`, `relIndex_nx1_nd_inf_ny4`, `prop_certificate`: full verification of
  Proposition `prop:certificate` (`|R : R ∩ L| = 2`, `e ∈ R \ L`), plus the dual linear
  certificate `dualCert_eWitness_inv_mul_tWitness` and `ny1_inf_ny2_inf_ny3_inf_ny4_eq_bot`.
-/

public section

namespace Papers.arxiv_2608_09543

/-! ## Binary Representatives of Vertices, Edge Differences, and Subgroups -/

/-- Binary coordinate representation of the nine relation-graph vertices `v_0, …, v_8`. -/
@[expose] def vertexBV (k : Fin 9) : GCoordBV :=
  match k with
  | 0 => ⟨0#8, 0#35⟩
  | 1 => mulBV (mulBV (gCoordBV 1) (gCoordBV 3)) (gCoordBV 5)
  | 2 => mulBV (gCoordBV 1) (gCoordBV 2)
  | 3 => gCoordBV 5
  | 4 => gCoordBV 4
  | 5 => gCoordBV 3
  | 6 => gCoordBV 2
  | 7 => gCoordBV 1
  | 8 => gCoordBV 0

/-- Binary coordinate representation of edge differences `[st] = v_s⁻¹ v_t`. -/
@[expose] def edgeDiffBV (s t : Fin 9) : GCoordBV := mulBV (invBV (vertexBV s)) (vertexBV t)

/-- Binary coordinate representation of the endpoint element `e = g_2 g_4 g_6`. -/
@[expose] def eBV : GCoordBV := mulBV (mulBV (gCoordBV 1) (gCoordBV 3)) (gCoordBV 5)

/-- Endpoint element `e = g_2 g_4 g_6` in `WitnessG`. -/
def eWitness : WitnessG := gWitness 1 * gWitness 3 * gWitness 5

theorem eWitness_def : eWitness = gWitness 1 * gWitness 3 * gWitness 5 := by rfl

theorem witnessGToBV_vertexW (k : Fin 9) : witnessGToBV (vertexW k) = vertexBV k := by
  fin_cases k <;> simp [vertexBV, mul_assoc] <;> rfl

theorem witnessGToBV_edgeDiffW (s t : Fin 9) :
    witnessGToBV (edgeDiffW s t) = edgeDiffBV s t := by
  rw [edgeDiffW_def, map_mul, map_inv, witnessGToBV_vertexW, witnessGToBV_vertexW]
  rfl

theorem witnessGToBV_eWitness : witnessGToBV eWitness = eBV := by
  rw [eWitness_def, map_mul, map_mul, witnessGToBV_gWitness, witnessGToBV_gWitness,
    witnessGToBV_gWitness]
  rfl

private lemma witnessGEquivGCoord_eq_bvToGCoord (x : WitnessG) :
    witnessGEquivGCoord x = bvToGCoord (witnessGToBV x) := by
  rw [witnessGToBV_apply, bvToGCoord_gCoordToBV]

private lemma witnessGEquivGCoord_edgeDiffW (s t : Fin 9) :
    witnessGEquivGCoord (edgeDiffW s t) = bvToGCoord (edgeDiffBV s t) := by
  rw [witnessGEquivGCoord_eq_bvToGCoord, witnessGToBV_edgeDiffW]

private lemma witnessGEquivGCoord_eWitness :
    witnessGEquivGCoord eWitness = bvToGCoord eBV := by
  rw [witnessGEquivGCoord_eq_bvToGCoord, witnessGToBV_eWitness]

private lemma map_normalClosure_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (S : Set G) :
    (Subgroup.normalClosure S).map e.toMonoidHom = Subgroup.normalClosure (e '' S) := by
  let K : Subgroup H := Subgroup.normalClosure (e '' S)
  have hK : K.Normal := Subgroup.normalClosure_normal
  have hKc : (K.comap e.toMonoidHom).Normal := inferInstance
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    exact Subgroup.normalClosure_le_normal fun x hx ↦
      Subgroup.subset_normalClosure ⟨x, hx, rfl⟩
  · have hmapN : ((Subgroup.normalClosure S).map e.toMonoidHom).Normal :=
      Subgroup.Normal.map Subgroup.normalClosure_normal e.toMonoidHom e.surjective
    apply Subgroup.normalClosure_le_normal
    rintro y ⟨x, hx, rfl⟩
    exact Subgroup.mem_map_of_mem e.toMonoidHom (Subgroup.subset_normalClosure hx)

private lemma map_normalClosure_edgePairs (ps : List (Fin 9 × Fin 9)) (S : Set WitnessG)
    (hS : S = {g | ∃ p ∈ ps, edgeDiffW p.1 p.2 = g}) :
    (Subgroup.normalClosure S).map witnessGEquivGCoord.toMonoidHom =
      (normalClosureRep (ps.map fun p ↦ edgeDiffBV p.1 p.2)).toSubgroup := by
  rw [hS, map_normalClosure_mulEquiv, normalClosureRep_toSubgroup]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨g, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨edgeDiffBV p.1 p.2, ⟨p, hp, rfl⟩, (witnessGEquivGCoord_edgeDiffW p.1 p.2).symm⟩
  · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨edgeDiffW p.1 p.2, ⟨p, hp, rfl⟩, witnessGEquivGCoord_edgeDiffW p.1 p.2⟩

/-- Certified `NormalRep` for `B_{x_1}`. -/
@[expose] def bx1Rep : NormalRep := normalClosureRep [edgeDiffBV 0 4, edgeDiffBV 3 6]
/-- Certified `NormalRep` for `B_{x_2}`. -/
@[expose] def bx2Rep : NormalRep :=
  normalClosureRep [edgeDiffBV 4 3, edgeDiffBV 3 7, edgeDiffBV 0 8]
/-- Certified `NormalRep` for `B_{x_3}`. -/
@[expose] def bx3Rep : NormalRep :=
  normalClosureRep [edgeDiffBV 0 5, edgeDiffBV 6 2, edgeDiffBV 8 2]
/-- Certified `NormalRep` for `B_{x_4}`. -/
@[expose] def bx4Rep : NormalRep :=
  normalClosureRep [edgeDiffBV 5 3, edgeDiffBV 7 2, edgeDiffBV 2 1]
/-- Certified `NormalRep` for `B_{y_1}`. -/
@[expose] def by1Rep : NormalRep :=
  normalClosureRep [edgeDiffBV 4 3, edgeDiffBV 6 2, edgeDiffBV 2 1]
/-- Certified `NormalRep` for `B_{y_2}`. -/
@[expose] def by2Rep : NormalRep :=
  normalClosureRep [edgeDiffBV 0 4, edgeDiffBV 7 2, edgeDiffBV 8 2]
/-- Certified `NormalRep` for `B_{y_3}`. -/
@[expose] def by3Rep : NormalRep :=
  normalClosureRep [edgeDiffBV 5 3, edgeDiffBV 3 6, edgeDiffBV 0 8]
/-- Certified `NormalRep` for `B_{y_4}`. -/
@[expose] def by4Rep : NormalRep :=
  normalClosureRep [edgeDiffBV 0 5, edgeDiffBV 3 7, edgeDiffBV 0 1]

/-- Certified `NormalRep` for `B_{x_4} ⊓ B_{y_4}`. -/
@[expose] def bx4InterBy4Rep : NormalRep := interRep bx4Rep by4Rep
/-- Certified `NormalRep` for `N_{a_{23}}`. -/
@[expose] def na23Rep : NormalRep := supRep (interRep bx2Rep by2Rep) (interRep bx3Rep by3Rep)
/-- Certified `NormalRep` for `N_{x_1}`. -/
@[expose] def nx1Rep : NormalRep := supRep bx1Rep (interRep by1Rep na23Rep)
/-- Certified `NormalRep` for `N_{q_{12}}`. -/
@[expose] def nq12Rep : NormalRep := supRep (interRep nx1Rep by2Rep) (interRep by1Rep bx2Rep)
/-- Certified `NormalRep` for `N_{q_{34}}`. -/
@[expose] def nq34Rep : NormalRep := supRep (interRep bx3Rep by4Rep) (interRep by3Rep bx4Rep)
/-- Certified `NormalRep` for `N_{q_{13}}`. -/
@[expose] def nq13Rep : NormalRep := supRep (interRep nx1Rep by3Rep) (interRep by1Rep bx3Rep)
/-- Certified `NormalRep` for `N_{q_{24}}`. -/
@[expose] def nq24Rep : NormalRep := supRep (interRep bx2Rep by4Rep) (interRep by2Rep bx4Rep)
/-- Certified `NormalRep` for `N_{q_{23}}`. -/
@[expose] def nq23Rep : NormalRep := supRep (interRep bx2Rep by3Rep) (interRep by2Rep bx3Rep)
/-- Certified `NormalRep` for `N_c`. -/
@[expose] def ncRep : NormalRep := supRep (interRep nq12Rep nq34Rep) (interRep nq13Rep nq24Rep)
/-- Certified `NormalRep` for `N_d`. -/
@[expose] def ndRep : NormalRep := supRep (interRep ncRep nq23Rep) (interRep bx4Rep by1Rep)
/-- Certified `NormalRep` for `R = N_d ⊓ N_{y_4}`. -/
@[expose] def rRep : NormalRep := interRep ndRep by4Rep
/-- Certified `NormalRep` for `L = N_{x_1}`. -/
@[expose] def lRep : NormalRep := nx1Rep
/-- Certified `NormalRep` for `R ⊓ L`. -/
@[expose] def rInterLRep : NormalRep := interRep rRep lRep
/-- Certified `NormalRep` for `N_{y_1} ⊓ N_{y_2} ⊓ N_{y_3} ⊓ N_{y_4}`. -/
@[expose] def y1234Rep : NormalRep := interRep by1Rep (interRep by2Rep (interRep by3Rep by4Rep))

theorem bx1Rep_valid : bx1Rep.valid = true := normalClosureRep_valid _
theorem bx2Rep_valid : bx2Rep.valid = true := normalClosureRep_valid _
theorem bx3Rep_valid : bx3Rep.valid = true := normalClosureRep_valid _
theorem bx4Rep_valid : bx4Rep.valid = true := normalClosureRep_valid _
theorem by1Rep_valid : by1Rep.valid = true := normalClosureRep_valid _
theorem by2Rep_valid : by2Rep.valid = true := normalClosureRep_valid _
theorem by3Rep_valid : by3Rep.valid = true := normalClosureRep_valid _
theorem by4Rep_valid : by4Rep.valid = true := normalClosureRep_valid _
theorem bx4InterBy4Rep_valid : bx4InterBy4Rep.valid = true :=
  interRep_valid bx4Rep_valid by4Rep_valid
theorem na23Rep_valid : na23Rep.valid = true := supRep_valid _ _
theorem nx1Rep_valid : nx1Rep.valid = true := supRep_valid _ _
theorem nq12Rep_valid : nq12Rep.valid = true := supRep_valid _ _
theorem nq34Rep_valid : nq34Rep.valid = true := supRep_valid _ _
theorem nq13Rep_valid : nq13Rep.valid = true := supRep_valid _ _
theorem nq24Rep_valid : nq24Rep.valid = true := supRep_valid _ _
theorem nq23Rep_valid : nq23Rep.valid = true := supRep_valid _ _
theorem ncRep_valid : ncRep.valid = true := supRep_valid _ _
theorem ndRep_valid : ndRep.valid = true := supRep_valid _ _
theorem rRep_valid : rRep.valid = true := interRep_valid ndRep_valid by4Rep_valid
theorem lRep_valid : lRep.valid = true := nx1Rep_valid
theorem rInterLRep_valid : rInterLRep.valid = true := interRep_valid rRep_valid lRep_valid
theorem y1234Rep_valid : y1234Rep.valid = true :=
  interRep_valid by1Rep_valid
    (interRep_valid by2Rep_valid (interRep_valid by3Rep_valid by4Rep_valid))

private lemma normalClosure_two_eq (p₁ p₂ : Fin 9 × Fin 9) :
    {edgeDiffW p₁.1 p₁.2, edgeDiffW p₂.1 p₂.2} =
      {g : WitnessG | ∃ p ∈ [p₁, p₂], edgeDiffW p.1 p.2 = g} := by
  ext g; simp [eq_comm]

private lemma normalClosure_three_eq (p₁ p₂ p₃ : Fin 9 × Fin 9) :
    {edgeDiffW p₁.1 p₁.2, edgeDiffW p₂.1 p₂.2, edgeDiffW p₃.1 p₃.2} =
      {g : WitnessG | ∃ p ∈ [p₁, p₂, p₃], edgeDiffW p.1 p.2 = g} := by
  ext g; simp [eq_comm]

theorem bx1Rep_toSubgroup : bx1Rep.toSubgroup = Bx1.map witnessGEquivGCoord.toMonoidHom := by
  rw [bx1Rep, Bx1_def]
  exact (map_normalClosure_edgePairs [(0, 4), (3, 6)] _ (normalClosure_two_eq _ _)).symm

theorem bx2Rep_toSubgroup : bx2Rep.toSubgroup = Bx2.map witnessGEquivGCoord.toMonoidHom := by
  rw [bx2Rep, Bx2_def]
  exact (map_normalClosure_edgePairs [(4, 3), (3, 7), (0, 8)] _
    (normalClosure_three_eq _ _ _)).symm

theorem bx3Rep_toSubgroup : bx3Rep.toSubgroup = Bx3.map witnessGEquivGCoord.toMonoidHom := by
  rw [bx3Rep, Bx3_def]
  exact (map_normalClosure_edgePairs [(0, 5), (6, 2), (8, 2)] _
    (normalClosure_three_eq _ _ _)).symm

theorem bx4Rep_toSubgroup : bx4Rep.toSubgroup = Bx4.map witnessGEquivGCoord.toMonoidHom := by
  rw [bx4Rep, Bx4_def]
  exact (map_normalClosure_edgePairs [(5, 3), (7, 2), (2, 1)] _
    (normalClosure_three_eq _ _ _)).symm

theorem by1Rep_toSubgroup : by1Rep.toSubgroup = By1.map witnessGEquivGCoord.toMonoidHom := by
  rw [by1Rep, By1_def]
  exact (map_normalClosure_edgePairs [(4, 3), (6, 2), (2, 1)] _
    (normalClosure_three_eq _ _ _)).symm

theorem by2Rep_toSubgroup : by2Rep.toSubgroup = By2.map witnessGEquivGCoord.toMonoidHom := by
  rw [by2Rep, By2_def]
  exact (map_normalClosure_edgePairs [(0, 4), (7, 2), (8, 2)] _
    (normalClosure_three_eq _ _ _)).symm

theorem by3Rep_toSubgroup : by3Rep.toSubgroup = By3.map witnessGEquivGCoord.toMonoidHom := by
  rw [by3Rep, By3_def]
  exact (map_normalClosure_edgePairs [(5, 3), (3, 6), (0, 8)] _
    (normalClosure_three_eq _ _ _)).symm

theorem by4Rep_toSubgroup : by4Rep.toSubgroup = By4.map witnessGEquivGCoord.toMonoidHom := by
  rw [by4Rep, By4_def]
  exact (map_normalClosure_edgePairs [(0, 5), (3, 7), (0, 1)] _
    (normalClosure_three_eq _ _ _)).symm

private lemma map_sup_witnessG (H K : Subgroup WitnessG) :
    (H ⊔ K).map witnessGEquivGCoord.toMonoidHom =
      H.map witnessGEquivGCoord.toMonoidHom ⊔ K.map witnessGEquivGCoord.toMonoidHom :=
  Subgroup.map_sup H K witnessGEquivGCoord.toMonoidHom

private lemma map_inf_witnessG (H K : Subgroup WitnessG) :
    (H ⊓ K).map witnessGEquivGCoord.toMonoidHom =
      H.map witnessGEquivGCoord.toMonoidHom ⊓ K.map witnessGEquivGCoord.toMonoidHom :=
  Subgroup.map_inf H K witnessGEquivGCoord.toMonoidHom witnessGEquivGCoord.injective

theorem bx4InterBy4Rep_toSubgroup :
    bx4InterBy4Rep.toSubgroup = (Bx4 ⊓ By4).map witnessGEquivGCoord.toMonoidHom := by
  rw [bx4InterBy4Rep, interRep_toSubgroup bx4Rep_valid by4Rep_valid, bx4Rep_toSubgroup,
    by4Rep_toSubgroup, ← map_inf_witnessG]

theorem na23Rep_toSubgroup : na23Rep.toSubgroup = Na23.map witnessGEquivGCoord.toMonoidHom := by
  rw [na23Rep, supRep_toSubgroup (interRep_valid bx2Rep_valid by2Rep_valid)
      (interRep_valid bx3Rep_valid by3Rep_valid),
    interRep_toSubgroup bx2Rep_valid by2Rep_valid, interRep_toSubgroup bx3Rep_valid by3Rep_valid,
    bx2Rep_toSubgroup, by2Rep_toSubgroup, bx3Rep_toSubgroup, by3Rep_toSubgroup,
    ← map_inf_witnessG, ← map_inf_witnessG, ← map_sup_witnessG, ← Na23_def]

theorem nx1Rep_toSubgroup : nx1Rep.toSubgroup = Nx1.map witnessGEquivGCoord.toMonoidHom := by
  rw [nx1Rep, supRep_toSubgroup bx1Rep_valid (interRep_valid by1Rep_valid na23Rep_valid),
    interRep_toSubgroup by1Rep_valid na23Rep_valid, bx1Rep_toSubgroup, by1Rep_toSubgroup,
    na23Rep_toSubgroup, ← map_inf_witnessG, ← map_sup_witnessG, ← Nx1_def]

theorem nq12Rep_toSubgroup : nq12Rep.toSubgroup = Nq12.map witnessGEquivGCoord.toMonoidHom := by
  rw [nq12Rep, supRep_toSubgroup (interRep_valid nx1Rep_valid by2Rep_valid)
      (interRep_valid by1Rep_valid bx2Rep_valid),
    interRep_toSubgroup nx1Rep_valid by2Rep_valid, interRep_toSubgroup by1Rep_valid bx2Rep_valid,
    nx1Rep_toSubgroup, by2Rep_toSubgroup, by1Rep_toSubgroup, bx2Rep_toSubgroup,
    ← Ny2_def, ← Ny1_def, ← Nx2_def, ← map_inf_witnessG, ← map_inf_witnessG, ← map_sup_witnessG,
    ← Nq12_def]

theorem nq34Rep_toSubgroup : nq34Rep.toSubgroup = Nq34.map witnessGEquivGCoord.toMonoidHom := by
  rw [nq34Rep, supRep_toSubgroup (interRep_valid bx3Rep_valid by4Rep_valid)
      (interRep_valid by3Rep_valid bx4Rep_valid),
    interRep_toSubgroup bx3Rep_valid by4Rep_valid, interRep_toSubgroup by3Rep_valid bx4Rep_valid,
    bx3Rep_toSubgroup, by4Rep_toSubgroup, by3Rep_toSubgroup, bx4Rep_toSubgroup,
    ← Nx3_def, ← Ny4_def, ← Ny3_def, ← Nx4_def, ← map_inf_witnessG, ← map_inf_witnessG,
    ← map_sup_witnessG, ← Nq34_def]

theorem nq13Rep_toSubgroup : nq13Rep.toSubgroup = Nq13.map witnessGEquivGCoord.toMonoidHom := by
  rw [nq13Rep, supRep_toSubgroup (interRep_valid nx1Rep_valid by3Rep_valid)
      (interRep_valid by1Rep_valid bx3Rep_valid),
    interRep_toSubgroup nx1Rep_valid by3Rep_valid, interRep_toSubgroup by1Rep_valid bx3Rep_valid,
    nx1Rep_toSubgroup, by3Rep_toSubgroup, by1Rep_toSubgroup, bx3Rep_toSubgroup,
    ← Ny3_def, ← Ny1_def, ← Nx3_def, ← map_inf_witnessG, ← map_inf_witnessG, ← map_sup_witnessG,
    ← Nq13_def]

theorem nq24Rep_toSubgroup : nq24Rep.toSubgroup = Nq24.map witnessGEquivGCoord.toMonoidHom := by
  rw [nq24Rep, supRep_toSubgroup (interRep_valid bx2Rep_valid by4Rep_valid)
      (interRep_valid by2Rep_valid bx4Rep_valid),
    interRep_toSubgroup bx2Rep_valid by4Rep_valid, interRep_toSubgroup by2Rep_valid bx4Rep_valid,
    bx2Rep_toSubgroup, by4Rep_toSubgroup, by2Rep_toSubgroup, bx4Rep_toSubgroup,
    ← Nx2_def, ← Ny4_def, ← Ny2_def, ← Nx4_def, ← map_inf_witnessG, ← map_inf_witnessG,
    ← map_sup_witnessG, ← Nq24_def]

theorem nq23Rep_toSubgroup : nq23Rep.toSubgroup = Nq23.map witnessGEquivGCoord.toMonoidHom := by
  rw [nq23Rep, supRep_toSubgroup (interRep_valid bx2Rep_valid by3Rep_valid)
      (interRep_valid by2Rep_valid bx3Rep_valid),
    interRep_toSubgroup bx2Rep_valid by3Rep_valid, interRep_toSubgroup by2Rep_valid bx3Rep_valid,
    bx2Rep_toSubgroup, by3Rep_toSubgroup, by2Rep_toSubgroup, bx3Rep_toSubgroup,
    ← Nx2_def, ← Ny3_def, ← Ny2_def, ← Nx3_def, ← map_inf_witnessG, ← map_inf_witnessG,
    ← map_sup_witnessG, ← Nq23_def]

theorem ncRep_toSubgroup : ncRep.toSubgroup = Nc.map witnessGEquivGCoord.toMonoidHom := by
  rw [ncRep, supRep_toSubgroup (interRep_valid nq12Rep_valid nq34Rep_valid)
      (interRep_valid nq13Rep_valid nq24Rep_valid),
    interRep_toSubgroup nq12Rep_valid nq34Rep_valid,
    interRep_toSubgroup nq13Rep_valid nq24Rep_valid,
    nq12Rep_toSubgroup, nq34Rep_toSubgroup, nq13Rep_toSubgroup, nq24Rep_toSubgroup,
    ← map_inf_witnessG, ← map_inf_witnessG, ← map_sup_witnessG, ← Nc_def]

theorem ndRep_toSubgroup : ndRep.toSubgroup = Nd.map witnessGEquivGCoord.toMonoidHom := by
  rw [ndRep, supRep_toSubgroup (interRep_valid ncRep_valid nq23Rep_valid)
      (interRep_valid bx4Rep_valid by1Rep_valid),
    interRep_toSubgroup ncRep_valid nq23Rep_valid, interRep_toSubgroup bx4Rep_valid by1Rep_valid,
    ncRep_toSubgroup, nq23Rep_toSubgroup, bx4Rep_toSubgroup, by1Rep_toSubgroup,
    ← Nx4_def, ← Ny1_def, ← map_inf_witnessG, ← map_inf_witnessG, ← map_sup_witnessG, ← Nd_def]

theorem rRep_toSubgroup :
    rRep.toSubgroup = (Nd ⊓ Ny4).map witnessGEquivGCoord.toMonoidHom := by
  rw [rRep, interRep_toSubgroup ndRep_valid by4Rep_valid, ndRep_toSubgroup, by4Rep_toSubgroup,
    ← Ny4_def, ← map_inf_witnessG]

theorem rInterLRep_toSubgroup :
    rInterLRep.toSubgroup = ((Nd ⊓ Ny4) ⊓ Nx1).map witnessGEquivGCoord.toMonoidHom := by
  rw [rInterLRep, interRep_toSubgroup rRep_valid lRep_valid, rRep_toSubgroup, lRep,
    nx1Rep_toSubgroup, ← map_inf_witnessG]

theorem y1234Rep_toSubgroup :
    y1234Rep.toSubgroup = (Ny1 ⊓ Ny2 ⊓ Ny3 ⊓ Ny4).map witnessGEquivGCoord.toMonoidHom := by
  rw [y1234Rep, interRep_toSubgroup by1Rep_valid (interRep_valid by2Rep_valid
      (interRep_valid by3Rep_valid by4Rep_valid)),
    interRep_toSubgroup by2Rep_valid (interRep_valid by3Rep_valid by4Rep_valid),
    interRep_toSubgroup by3Rep_valid by4Rep_valid,
    by1Rep_toSubgroup, by2Rep_toSubgroup, by3Rep_toSubgroup, by4Rep_toSubgroup,
    ← Ny1_def, ← Ny2_def, ← Ny3_def, ← Ny4_def,
    ← map_inf_witnessG, ← map_inf_witnessG, ← map_inf_witnessG, inf_assoc, inf_assoc]

/-! ## Appendix A, Part A: Containment `B_{x_4} ⊓ B_{y_4} ≤ N_{a_{23}}` (`eq:collision`) -/

private lemma bx4InterBy4_le_na23_dec : leRep bx4InterBy4Rep na23Rep = true := by decide

/-- Equation (`eq:collision`): `B_{x_4} ∩ B_{y_4} ≤ N_{a_{23}}`. -/
theorem bx4_inf_by4_le_na23 : Bx4 ⊓ By4 ≤ Na23 := by
  have hle : bx4InterBy4Rep.toSubgroup ≤ na23Rep.toSubgroup :=
    (leRep_eq_true_iff na23Rep_valid).mp bx4InterBy4_le_na23_dec
  rw [bx4InterBy4Rep_toSubgroup, na23Rep_toSubgroup] at hle
  intro x hx
  have hmem : witnessGEquivGCoord x ∈ Na23.map witnessGEquivGCoord.toMonoidHom :=
    hle (Subgroup.mem_map_of_mem witnessGEquivGCoord.toMonoidHom hx)
  simpa using Subgroup.mem_map_equiv.mp hmem

/-! ## Appendix A, Part B: Relation-Graph Membership `e ∈ N_d ⊓ N_{y_4}` -/

/-- Algebraic proof of `e = g_2 g_4 g_6 ∈ N_d` from shared edge differences (Appendix A, Part B). -/
theorem eWitness_mem_nd : eWitness ∈ Nd := by
  have h08 : edgeDiffW 0 8 ∈ Bx2 ⊓ By3 := by
    refine ⟨?_, ?_⟩
    · rw [Bx2_def]; exact Subgroup.subset_normalClosure (by simp)
    · rw [By3_def]; exact Subgroup.subset_normalClosure (by simp)
  have h82 : edgeDiffW 8 2 ∈ Bx3 ⊓ By2 := by
    refine ⟨?_, ?_⟩
    · rw [Bx3_def]; exact Subgroup.subset_normalClosure (by simp)
    · rw [By2_def]; exact Subgroup.subset_normalClosure (by simp)
  have hq23 : gWitness 1 * gWitness 2 ∈ Nq23 := by
    have hprod : edgeDiffW 0 8 * edgeDiffW 8 2 = gWitness 1 * gWitness 2 := by
      rw [edgeDiffW_08, edgeDiffW_82]; group
    rw [← hprod, Nq23_def, Nx2_def, Ny3_def, Ny2_def, Nx3_def]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨h08.1, h08.2⟩)
      (Subgroup.mem_sup_right ⟨h82.2, h82.1⟩)
  have h04 : edgeDiffW 0 4 ∈ Nx1 ⊓ Ny2 := by
    refine ⟨?_, ?_⟩
    · rw [Nx1_def]; exact Subgroup.mem_sup_left
        (by rw [Bx1_def]; exact Subgroup.subset_normalClosure (by simp))
    · rw [Ny2_def, By2_def]; exact Subgroup.subset_normalClosure (by simp)
  have h43 : edgeDiffW 4 3 ∈ Ny1 ⊓ Nx2 := by
    refine ⟨?_, ?_⟩
    · rw [Ny1_def, By1_def]; exact Subgroup.subset_normalClosure (by simp)
    · rw [Nx2_def, Bx2_def]; exact Subgroup.subset_normalClosure (by simp)
  have hq12 : gWitness 5 ∈ Nq12 := by
    have hprod : edgeDiffW 0 4 * edgeDiffW 4 3 = gWitness 5 := by
      rw [edgeDiffW_04, edgeDiffW_43]; group
    rw [← hprod, Nq12_def]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h04) (Subgroup.mem_sup_right h43)
  have h05 : edgeDiffW 0 5 ∈ Nx3 ⊓ Ny4 := by
    refine ⟨?_, ?_⟩
    · rw [Nx3_def, Bx3_def]; exact Subgroup.subset_normalClosure (by simp)
    · rw [Ny4_def, By4_def]; exact Subgroup.subset_normalClosure (by simp)
  have h53 : edgeDiffW 5 3 ∈ Ny3 ⊓ Nx4 := by
    refine ⟨?_, ?_⟩
    · rw [Ny3_def, By3_def]; exact Subgroup.subset_normalClosure (by simp)
    · rw [Nx4_def, Bx4_def]; exact Subgroup.subset_normalClosure (by simp)
  have hq34 : gWitness 5 ∈ Nq34 := by
    have hprod : edgeDiffW 0 5 * edgeDiffW 5 3 = gWitness 5 := by
      rw [edgeDiffW_05, edgeDiffW_53]; group
    rw [← hprod, Nq34_def]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h05) (Subgroup.mem_sup_right h53)
  have h36 : edgeDiffW 3 6 ∈ Nx1 ⊓ Ny3 := by
    refine ⟨?_, ?_⟩
    · rw [Nx1_def]; exact Subgroup.mem_sup_left
        (by rw [Bx1_def]; exact Subgroup.subset_normalClosure (by simp))
    · rw [Ny3_def, By3_def]; exact Subgroup.subset_normalClosure (by simp)
  have h62 : edgeDiffW 6 2 ∈ Ny1 ⊓ Nx3 := by
    refine ⟨?_, ?_⟩
    · rw [Ny1_def, By1_def]; exact Subgroup.subset_normalClosure (by simp)
    · rw [Nx3_def, Bx3_def]; exact Subgroup.subset_normalClosure (by simp)
  have hq13 : (gWitness 5)⁻¹ * gWitness 1 * gWitness 2 ∈ Nq13 := by
    have hprod : edgeDiffW 3 6 * edgeDiffW 6 2 = (gWitness 5)⁻¹ * gWitness 1 * gWitness 2 := by
      rw [edgeDiffW_36, edgeDiffW_62]; group
    rw [← hprod, Nq13_def]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h36) (Subgroup.mem_sup_right h62)
  have h37 : edgeDiffW 3 7 ∈ Nx2 ⊓ Ny4 := by
    refine ⟨?_, ?_⟩
    · rw [Nx2_def, Bx2_def]; exact Subgroup.subset_normalClosure (by simp)
    · rw [Ny4_def, By4_def]; exact Subgroup.subset_normalClosure (by simp)
  have h72 : edgeDiffW 7 2 ∈ Ny2 ⊓ Nx4 := by
    refine ⟨?_, ?_⟩
    · rw [Ny2_def, By2_def]; exact Subgroup.subset_normalClosure (by simp)
    · rw [Nx4_def, Bx4_def]; exact Subgroup.subset_normalClosure (by simp)
  have hq24 : (gWitness 5)⁻¹ * gWitness 1 * gWitness 2 ∈ Nq24 := by
    have hprod : edgeDiffW 3 7 * edgeDiffW 7 2 = (gWitness 5)⁻¹ * gWitness 1 * gWitness 2 := by
      rw [edgeDiffW_37, edgeDiffW_72]
    rw [← hprod, Nq24_def]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h37) (Subgroup.mem_sup_right h72)
  have hc : gWitness 1 * gWitness 2 ∈ Nc := by
    have hprod : gWitness 5 * ((gWitness 5)⁻¹ * gWitness 1 * gWitness 2) =
        gWitness 1 * gWitness 2 := by group
    rw [← hprod, Nc_def]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hq12, hq34⟩)
      (Subgroup.mem_sup_right ⟨hq13, hq24⟩)
  have h21 : edgeDiffW 2 1 ∈ Nx4 ⊓ Ny1 := by
    refine ⟨?_, ?_⟩
    · rw [Nx4_def, Bx4_def]; exact Subgroup.subset_normalClosure (by simp)
    · rw [Ny1_def, By1_def]; exact Subgroup.subset_normalClosure (by simp)
  have hprod : (gWitness 1 * gWitness 2) * edgeDiffW 2 1 = eWitness := by
    rw [edgeDiffW_21, eWitness_def]; group
  rw [← hprod, Nd_def]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hc, hq23⟩) (Subgroup.mem_sup_right h21)

/-- `e = g_2 g_4 g_6 ∈ N_{y_4}` immediately from edge `[01]`. -/
theorem eWitness_mem_ny4 : eWitness ∈ Ny4 := by
  rw [eWitness_def, ← edgeDiffW_01, Ny4_def, By4_def]
  exact Subgroup.subset_normalClosure (by simp)

/-- Endpoint membership `e ∈ R = N_d ⊓ N_{y_4}` (Appendix A, Part B). -/
theorem eWitness_mem_r : eWitness ∈ Nd ⊓ Ny4 := ⟨eWitness_mem_nd, eWitness_mem_ny4⟩

/-! ## Appendix A, Part C: Index Two and Endpoint Exclusion (`prop:certificate`) -/

private lemma memRep_nx1_eBV_false : memRep nx1Rep eBV = false := by decide
private lemma rRep_dim_dec : rRep.lifts.length = 1 ∧ rRep.cBasis.length = 11 := by decide
private lemma rInterLRep_dim_dec : rInterLRep.lifts.length = 0 ∧ rInterLRep.cBasis.length = 11 := by
  decide
private lemma y1234Rep_dim_dec : y1234Rep.lifts.length = 0 ∧ y1234Rep.cBasis.length = 0 := by
  decide

/-- Endpoint exclusion `e ∉ L = N_{x_1}` (`prop:certificate`). -/
theorem eWitness_not_mem_nx1 : eWitness ∉ Nx1 := by
  intro he
  have hmem : bvToGCoord eBV ∈ nx1Rep.toSubgroup := by
    rw [nx1Rep_toSubgroup, ← witnessGEquivGCoord_eWitness]
    exact Subgroup.mem_map_of_mem witnessGEquivGCoord.toMonoidHom he
  have ht := (memRep_eq_true_iff nx1Rep_valid eBV).mpr hmem
  rw [memRep_nx1_eBV_false] at ht
  exact Bool.false_ne_true ht

/-- Cardinality of `R = N_d ⊓ N_{y_4}` equals `2 ^ 12` (`|π(R)| = 2^1`, `|C_R| = 2^11`). -/
theorem card_nd_inf_ny4 : Nat.card ↥(Nd ⊓ Ny4) = 2 ^ 12 := by
  have hcard : Nat.card ↥rRep.toSubgroup = 2 ^ 12 := by
    rw [card_normalRep rRep_valid, rRep_dim_dec.1, rRep_dim_dec.2]
  rw [rRep_toSubgroup,
    ← Nat.card_congr ((Subgroup.equivMapOfInjective _ _ witnessGEquivGCoord.injective).toEquiv)]
    at hcard
  exact hcard

/-- Cardinality of `R ⊓ L = (N_d ⊓ N_{y_4}) ⊓ N_{x_1}` equals `2 ^ 11`. -/
theorem card_nd_inf_ny4_inf_nx1 : Nat.card ↥((Nd ⊓ Ny4) ⊓ Nx1) = 2 ^ 11 := by
  have hcard : Nat.card ↥rInterLRep.toSubgroup = 2 ^ 11 := by
    rw [card_normalRep rInterLRep_valid, rInterLRep_dim_dec.1, rInterLRep_dim_dec.2]
  rw [rInterLRep_toSubgroup,
    ← Nat.card_congr ((Subgroup.equivMapOfInjective _ _ witnessGEquivGCoord.injective).toEquiv)]
    at hcard
  exact hcard

/-- Endpoint relative index `|R : R ∩ L| = 2` (`prop:certificate`). -/
theorem relIndex_nx1_nd_inf_ny4 : Nx1.relIndex (Nd ⊓ Ny4) = 2 := by
  have hmul : Nx1.relIndex (Nd ⊓ Ny4) * Nat.card ↥((Nd ⊓ Ny4) ⊓ Nx1) = Nat.card ↥(Nd ⊓ Ny4) := by
    simpa only [inf_comm] using Subgroup.relIndex_mul_card Nx1 (Nd ⊓ Ny4)
  rw [card_nd_inf_ny4_inf_nx1, card_nd_inf_ny4] at hmul
  have h211 : (0 : ℕ) < 2 ^ 11 := by positivity
  exact Nat.eq_of_mul_eq_mul_right h211 (by simpa [mul_comm] using hmul)

/-- **Proposition `prop:certificate`**: containment `B_{x_4} ⊓ B_{y_4} ≤ N_{a_{23}}`, endpoint
non-membership `e ∈ (N_d ⊓ N_{y_4}) \ N_{x_1}`, and relative index
`|(N_d ⊓ N_{y_4}) : R ⊓ L| = 2`. -/
theorem prop_certificate :
    Bx4 ⊓ By4 ≤ Na23 ∧ eWitness ∈ Nd ⊓ Ny4 ∧ eWitness ∉ Nx1 ∧
      Nx1.relIndex (Nd ⊓ Ny4) = 2 :=
  ⟨bx4_inf_by4_le_na23, eWitness_mem_r, eWitness_not_mem_nx1, relIndex_nx1_nd_inf_ny4⟩

/-- Explicit five central basis vectors of `B_{x_4} ⊓ B_{y_4}` from `eq:collision-basis`
(`c_{46}`, `c_{23} + c_{36}`, `c_{34}`, `c_{24} + c_{26}`, `s_4`), encoded in `BitVec 35`. -/
@[expose] def collisionBasisBV : List (BitVec 35) :=
  [ BitVec.twoPow 35 20,
    BitVec.twoPow 35 9 ^^^ BitVec.twoPow 35 19,
    BitVec.twoPow 35 12,
    BitVec.twoPow 35 11 ^^^ BitVec.twoPow 35 18,
    BitVec.twoPow 35 3 ]

private lemma bvToC35_twoPow_inl (i : {i : Fin 8 // i ≠ 5}) :
    bvToC35 (BitVec.twoPow 35 (c35ToIdx (Sum.inl i)).val) = sBasis35 i := by
  ext j
  · simp only [bvToC35_fst, bvToVec_apply, sBasis35_fst, BitVec.getLsbD_twoPow]
    by_cases hj : j = i
    · subst hj; simp [(c35ToIdx (Sum.inl j)).isLt]
    · have hne : (c35ToIdx (Sum.inl i)).val ≠ (c35ToIdx (Sum.inl j)).val := fun h ↦
        hj (by simpa using c35IdxEquiv.injective (Fin.ext h.symm))
      simp [hne, hj]
  · simp only [bvToC35_snd, bvToVec_apply, sBasis35_snd, BitVec.getLsbD_twoPow]
    have hne : (c35ToIdx (Sum.inl i)).val ≠ (c35ToIdx (Sum.inr j)).val := fun h ↦
      nomatch (c35IdxEquiv.injective (Fin.ext h))
    simp [hne]

private lemma bvToC35_twoPow_inr (i j : Fin 8) (hij : i < j) :
    bvToC35 (BitVec.twoPow 35 (c35ToIdx (Sum.inr ⟨(i, j), hij⟩)).val) = cBasis35 i j hij := by
  ext k
  · simp only [bvToC35_fst, bvToVec_apply, cBasis35_fst, BitVec.getLsbD_twoPow]
    have hne : (c35ToIdx (Sum.inr ⟨(i, j), hij⟩)).val ≠ (c35ToIdx (Sum.inl k)).val := fun h ↦
      nomatch (c35IdxEquiv.injective (Fin.ext h))
    simp [hne]
  · simp only [bvToC35_snd, bvToVec_apply, cBasis35_snd, BitVec.getLsbD_twoPow]
    by_cases hk : k = ⟨(i, j), hij⟩
    · subst hk; simp [(c35ToIdx (Sum.inr ⟨(i, j), hij⟩)).isLt]
    · have hne : (c35ToIdx (Sum.inr ⟨(i, j), hij⟩)).val ≠ (c35ToIdx (Sum.inr k)).val := fun h ↦
        hk (by simpa using c35IdxEquiv.injective (Fin.ext h.symm))
      simp [hne, hk]

private lemma collisionBasisBV_eq :
    collisionBasisBV =
      [ c35ToBV (cBasis35 3 5 (by decide)),
        c35ToBV (cBasis35 1 2 (by decide) + cBasis35 2 5 (by decide)),
        c35ToBV (cBasis35 2 3 (by decide)),
        c35ToBV (cBasis35 1 3 (by decide) + cBasis35 1 5 (by decide)),
        c35ToBV (sBasis35 ⟨3, by decide⟩) ] := by
  have h1 : bvToC35 (BitVec.twoPow 35 20) = cBasis35 3 5 (by decide) :=
    bvToC35_twoPow_inr 3 5 (by decide)
  have h2 : bvToC35 (BitVec.twoPow 35 9 ^^^ BitVec.twoPow 35 19) =
      cBasis35 1 2 (by decide) + cBasis35 2 5 (by decide) := by
    rw [bvToC35_xor]; exact congrArg₂ (· + ·)
      (bvToC35_twoPow_inr 1 2 (by decide)) (bvToC35_twoPow_inr 2 5 (by decide))
  have h3 : bvToC35 (BitVec.twoPow 35 12) = cBasis35 2 3 (by decide) :=
    bvToC35_twoPow_inr 2 3 (by decide)
  have h4 : bvToC35 (BitVec.twoPow 35 11 ^^^ BitVec.twoPow 35 18) =
      cBasis35 1 3 (by decide) + cBasis35 1 5 (by decide) := by
    rw [bvToC35_xor]; exact congrArg₂ (· + ·)
      (bvToC35_twoPow_inr 1 3 (by decide)) (bvToC35_twoPow_inr 1 5 (by decide))
  have h5 : bvToC35 (BitVec.twoPow 35 3) = sBasis35 ⟨3, by decide⟩ :=
    bvToC35_twoPow_inl ⟨3, by decide⟩
  rw [← h1, ← h2, ← h3, ← h4, ← h5]
  simp only [c35ToBV_bvToC35]; rfl

private lemma collisionBasis_mem_dec :
    collisionBasisBV.all (fun w ↦ memRep bx4InterBy4Rep ⟨0#8, w⟩) = true := by decide

private lemma collisionBasis_dim_dec :
    bx4InterBy4Rep.lifts.length = 0 ∧ bx4InterBy4Rep.cBasis.length = 5 := by decide

/-- Cardinality `|B_{x_4} ⊓ B_{y_4}| = 2^5` matching the five central generators in
`eq:collision-basis`. -/
theorem card_bx4_inf_by4 : Nat.card ↥(Bx4 ⊓ By4) = 2 ^ 5 := by
  have hcard : Nat.card ↥bx4InterBy4Rep.toSubgroup = 2 ^ 5 := by
    rw [card_normalRep bx4InterBy4Rep_valid, collisionBasis_dim_dec.1, collisionBasis_dim_dec.2]
  rw [bx4InterBy4Rep_toSubgroup,
    ← Nat.card_congr ((Subgroup.equivMapOfInjective _ _ witnessGEquivGCoord.injective).toEquiv)]
    at hcard
  exact hcard

/-- Every explicit generator in `eq:collision-basis` belongs to `B_{x_4} ⊓ B_{y_4}`. -/
theorem collisionBasisBV_mem_bx4_inf_by4 {w : BitVec 35} (hw : w ∈ collisionBasisBV) :
    witnessGEquivGCoord.symm ⟨0, bvToC35 w⟩ ∈ Bx4 ⊓ By4 := by
  have hmem : bvToGCoord ⟨0#8, w⟩ ∈ bx4InterBy4Rep.toSubgroup := by
    rw [← memRep_eq_true_iff bx4InterBy4Rep_valid]
    exact List.all_eq_true.mp collisionBasis_mem_dec w hw
  rw [bx4InterBy4Rep_toSubgroup] at hmem
  have hmem' := Subgroup.mem_map_equiv.mp hmem
  simpa only [bvToGCoord_def, bvToVec_zero] using hmem'

/-- Dual central functional `λ = s_2^* + c_{13}^* + c_{14}^* + c_{16}^* + c_{23}^* +
c_{24}^* + c_{26}^* + c_{34}^* + c_{46}^*` from Appendix A, Part C. -/
@[expose] def dualCertLambdaBV : BitVec 35 :=
  BitVec.twoPow 35 1 ^^^ BitVec.twoPow 35 8 ^^^ BitVec.twoPow 35 10 ^^^
  BitVec.twoPow 35 17 ^^^ BitVec.twoPow 35 9 ^^^ BitVec.twoPow 35 11 ^^^
  BitVec.twoPow 35 18 ^^^ BitVec.twoPow 35 12 ^^^ BitVec.twoPow 35 20

/-- Fast recursive parity inner product of a dual functional `d` with `w : BitVec 35`. -/
@[expose] def evalDualAux (d w : BitVec 35) : ℕ → Bool
  | 0 => false
  | k + 1 => xor (evalDualAux d w k) (d.getLsbD k && w.getLsbD k)

/-- Binary inner product of a dual functional `d` with a central vector `w` over `𝔽₂`. -/
@[expose] def evalDualBV (d w : BitVec 35) : Bool := evalDualAux d w 35

/-- Explicit element `t = (g_2 g_3 g_4)(g_3 g_6)` in `GCoordBV` from Appendix A, Part C. -/
@[expose] def tBV : GCoordBV :=
  mulBV (mulBV (mulBV (gCoordBV 1) (gCoordBV 2)) (gCoordBV 3)) (mulBV (gCoordBV 2) (gCoordBV 5))

private lemma dualCert_vanishes_lRep_dec :
    lRep.cBasis.all (fun row ↦ !evalDualBV dualCertLambdaBV row.2) = true := by decide

private lemma dualCert_e_inv_t_u_dec : (mulBV (invBV eBV) tBV).u = 0#8 := by decide
private lemma dualCert_e_inv_t_c_dec :
    (mulBV (invBV eBV) tBV).c = BitVec.twoPow 35 2 ^^^ BitVec.twoPow 35 12 := by decide

private lemma dualCert_eval_diff_dec :
    evalDualBV dualCertLambdaBV (BitVec.twoPow 35 2 ^^^ BitVec.twoPow 35 12) = true := by decide

private lemma s3_add_c34_eq_bv :
    c35ToBV (sBasis35 ⟨2, by decide⟩ + cBasis35 2 3 (by decide)) =
      BitVec.twoPow 35 2 ^^^ BitVec.twoPow 35 12 := by
  have h : bvToC35 (BitVec.twoPow 35 2 ^^^ BitVec.twoPow 35 12) =
      sBasis35 ⟨2, by decide⟩ + cBasis35 2 3 (by decide) := by
    rw [bvToC35_xor]
    exact congrArg₂ (· + ·) (bvToC35_twoPow_inl ⟨2, by decide⟩)
      (bvToC35_twoPow_inr 2 3 (by decide))
  rw [← h, c35ToBV_bvToC35]

/-- Explicit dual-certificate identity `(e⁻¹ * t) = (0, s_3 + c_{34})` and `λ(s_3 + c_{34}) = 1`
(Appendix A, Part C). -/
theorem dualCert_eWitness_inv_mul_tWitness :
    witnessGEquivGCoord ((eWitness)⁻¹ * (gWitness 1 * gWitness 2 * gWitness 3 *
        (gWitness 2 * gWitness 5))) =
      ⟨0, sBasis35 ⟨2, by decide⟩ + cBasis35 2 3 (by decide)⟩ ∧
    evalDualBV dualCertLambdaBV
      (c35ToBV (sBasis35 ⟨2, by decide⟩ + cBasis35 2 3 (by decide))) = true ∧
    ∀ row ∈ lRep.cBasis, evalDualBV dualCertLambdaBV row.2 = false := by
  refine ⟨?_, ?_, fun row hrow ↦ ?_⟩
  · apply gCoordEquivBV.injective
    have ht : gCoordEquivBV (witnessGEquivGCoord ((eWitness)⁻¹ * (gWitness 1 * gWitness 2 *
        gWitness 3 * (gWitness 2 * gWitness 5)))) = mulBV (invBV eBV) tBV := by
      simp only [eWitness_def, map_mul, map_inv, witnessGEquivGCoord_gWitness, gCoordEquivBV_apply,
        gCoordToBV_gCoord]; rfl
    have heq : mulBV (invBV eBV) tBV = ⟨0#8, BitVec.twoPow 35 2 ^^^ BitVec.twoPow 35 12⟩ :=
      GCoordBV.ext dualCert_e_inv_t_u_dec dualCert_e_inv_t_c_dec
    rw [ht, heq, ← s3_add_c34_eq_bv]
    apply bvToGCoord_injective
    rw [gCoordEquivBV_apply, bvToGCoord_gCoordToBV]
    exact GCoord.ext (by simp) (by simp)
  · rw [s3_add_c34_eq_bv]; exact dualCert_eval_diff_dec
  · simpa using List.all_eq_true.mp dualCert_vanishes_lRep_dec row hrow

/-- Trivial intersection `N_{y_1} ⊓ N_{y_2} ⊓ N_{y_3} ⊓ N_{y_4} = ⊥` (Section 5 / Appendix A). -/
theorem ny1_inf_ny2_inf_ny3_inf_ny4_eq_bot : Ny1 ⊓ Ny2 ⊓ Ny3 ⊓ Ny4 = ⊥ := by
  have hcard : Nat.card ↥y1234Rep.toSubgroup = 1 := by
    rw [card_normalRep y1234Rep_valid, y1234Rep_dim_dec.1, y1234Rep_dim_dec.2]; norm_num
  rw [y1234Rep_toSubgroup] at hcard
  rw [← Nat.card_congr ((Subgroup.equivMapOfInjective _ _ witnessGEquivGCoord.injective).toEquiv)]
    at hcard
  exact Subgroup.card_eq_one.mp hcard

end Papers.arxiv_2608_09543

end
