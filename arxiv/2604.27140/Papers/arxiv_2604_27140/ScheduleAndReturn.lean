module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 5-torus for odd modulus", arXiv:2604.27140, https://arxiv.org/abs/2604.27140v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27140.Defs

/-!
# Coloring Schedules, Cyclic Equivariance, Normalized Return Maps, and Flight Lemmas

This module formalizes Sections 4 and 6 of SangHyun Park,
*Hamilton decompositions of the directed 5-torus for odd modulus* (`arXiv:2604.27140v1`),
together with flight-iteration lemmas for $G$ and the single-cycle criterion on finite sets:

1. **Coloring schedules and layer maps** (Section 4):
   - Schedules `directionScheduleGe5` ($\mathrm{Sch}_{\ge 5}$) and `directionSchedule3`
     ($\mathrm{Sch}_3$), unified as `directionSchedule`.
   - Bijectivity `bijective_directionSchedule` of every row $c \mapsto d_t(w,c)$.
   - Color-$c$ step map `torusColorStep`, color-$c$ subdigraph `colorDigraph` ($E_c$), colored
     layer map `layerMap` ($P_{t,c}$), non-constant layer maps `nonConstLayerMap` ($P_c$) and
     `layerMapP` ($P = P_0$), and the $m$-step return map `colorReturnMap` ($R_c$).
2. **Cyclic equivariance and normalized return maps**
   (Section 4.1 & Section 6):
   - Coordinate rotation `coordRot` ($\rho_c$), zero-set shift `zeroSet_coordRot`, equation
     $(\mathrm{Rot})$ (`coordRot_qVec`), and equation $(P_c)$ (`nonConstLayerMap_coordRot`).
   - Normalized color return `normalizedColorReturn` ($G_c$), normalized return
     `normalizedReturnG` ($G = G_0$), equation $(\mathrm{CG})$
     (`normalizedColorReturn_coordRot`), and coordinate formulas $(G_1)$ and $(G_2)$.
3. **Single-step evaluations, flight-iteration lemmas, and `IsSingleCycle`**:
   - Explicit evaluations of $G(w)$ for $p(Z(w)) \in \{0,1,2,3,4\}$.
   - Flight Lemmas A, B, and C for constant-selector runs of $p = 0$ and $p = 4$.
   - `IsSingleCycle`, conjugacy invariance `isSingleCycle_conj_iff`, and equivalence to
     `Digraph.HasDirectedHamiltonCycle`.
-/

public section

namespace Papers.arxiv_2604_27140

open Finset Function

/-! ### Section 4 & 6: Coloring Schedules, Cyclic Equivariance, and Normalized Return Maps -/

/-- The coloring schedule $(\mathrm{Sch}_{\ge 5})$ for odd $m \ge 5$ (`d5_odd.tex:206-215`):
$d_0(w,c) = c$, $d_1(w,c) = \Lambda_1(S(w))(c)$, $d_2(w,c) = c + 3$, $d_3(w,c) = c + 4$,
and $d_t(w,c) = c$ for $4 \le t \le m - 1$. -/
def directionScheduleGe5 {m : ℕ} (t : ZMod m) (w : RootFlat m) (c : ZMod 5) : ZMod 5 :=
  if t.val = 0 then c
  else if t.val = 1 then lambda1Fun (shiftedZeroSet w) c
  else if t.val = 2 then c + 3
  else if t.val = 3 then c + 4
  else c

theorem directionScheduleGe5_apply {m : ℕ} (t : ZMod m) (w : RootFlat m) (c : ZMod 5) :
    directionScheduleGe5 t w c =
      if t.val = 0 then c
      else if t.val = 1 then lambda1Fun (shiftedZeroSet w) c
      else if t.val = 2 then c + 3
      else if t.val = 3 then c + 4
      else c := by rfl

/-- The coloring schedule $(\mathrm{Sch}_3)$ for $m = 3$ (`d5_odd.tex:217-222`):
$d_0(w,c) = c + 4$, $d_1(w,c) = \Lambda_1(S(w))(c)$, $d_2(w,c) = c + 3$. -/
def directionSchedule3 {m : ℕ} (t : ZMod m) (w : RootFlat m) (c : ZMod 5) : ZMod 5 :=
  if t.val = 0 then c + 4
  else if t.val = 1 then lambda1Fun (shiftedZeroSet w) c
  else c + 3

theorem directionSchedule3_apply {m : ℕ} (t : ZMod m) (w : RootFlat m) (c : ZMod 5) :
    directionSchedule3 t w c =
      if t.val = 0 then c + 4
      else if t.val = 1 then lambda1Fun (shiftedZeroSet w) c
      else c + 3 := by rfl

/-- The unified coloring schedule $d_t(w,c) \in \mathbb{Z}_5$, selecting $(\mathrm{Sch}_3)$ when
$m = 3$ and $(\mathrm{Sch}_{\ge 5})$ otherwise (`d5_odd.tex:206-223`). -/
def directionSchedule {m : ℕ} (t : ZMod m) (w : RootFlat m) (c : ZMod 5) : ZMod 5 :=
  if m = 3 then directionSchedule3 t w c else directionScheduleGe5 t w c

theorem directionSchedule_apply {m : ℕ} (t : ZMod m) (w : RootFlat m) (c : ZMod 5) :
    directionSchedule t w c =
      if m = 3 then directionSchedule3 t w c else directionScheduleGe5 t w c := by rfl

/-- Every row $c \mapsto d_t(w,c)$ of either coloring schedule is a permutation of $\mathbb{Z}_5$
(`d5_odd.tex:224-225`). -/
theorem bijective_directionSchedule {m : ℕ} (t : ZMod m) (w : RootFlat m) :
    Function.Bijective (directionSchedule t w) := by
  unfold directionSchedule directionSchedule3 directionScheduleGe5
  split_ifs
  · exact (Equiv.addRight (4 : ZMod 5)).bijective
  · exact bijective_lambda1Fun (shiftedZeroSet w)
  · exact (Equiv.addRight (3 : ZMod 5)).bijective
  · exact Function.bijective_id
  · exact bijective_lambda1Fun (shiftedZeroSet w)
  · exact (Equiv.addRight (3 : ZMod 5)).bijective
  · exact (Equiv.addRight (4 : ZMod 5)).bijective
  · exact Function.bijective_id

/-- The color-$c$ step map on the torus $(\mathbb{Z}_m)^5$:
$x \mapsto x + e_{d_{\sigma(x)}(\iota_{\sigma(x)} x, c)}$ (`d5_odd.tex:228-231`). -/
def torusColorStep (m : ℕ) (c : ZMod 5) (x : Vertex m) : Vertex m :=
  x + stdBasis m (directionSchedule (sigmaSum m x) (iotaRootFlat m x) c)

theorem torusColorStep_apply (m : ℕ) (c : ZMod 5) (x : Vertex m) :
    torusColorStep m c x =
      x + stdBasis m (directionSchedule (sigmaSum m x) (iotaRootFlat m x) c) := by rfl

/-- The color-$c$ subdigraph $((\mathbb{Z}_m)^5, E_c)$ of $D_5(m)$ (`d5_odd.tex:228-231`). -/
def colorDigraph (m : ℕ) (c : ZMod 5) : Digraph (Vertex m) where
  Adj x y := y = torusColorStep m c x

@[simp]
theorem colorDigraph_adj {m : ℕ} (c : ZMod 5) (x y : Vertex m) :
    (colorDigraph m c).Adj x y ↔ y = torusColorStep m c x := by rfl

/-- The explicit color-$c$ arc set $E_c$ (`d5_odd.tex:228-231`). -/
def colorArcSet (m : ℕ) (c : ZMod 5) : Set (Vertex m × Vertex m) :=
  (colorDigraph m c).arcSet

theorem colorArcSet_def (m : ℕ) (c : ZMod 5) :
    colorArcSet m c = (colorDigraph m c).arcSet := by rfl

@[simp]
theorem mem_colorArcSet_iff {m : ℕ} {c : ZMod 5} {e : Vertex m × Vertex m} :
    e ∈ colorArcSet m c ↔ e.2 = torusColorStep m c e.1 := by rfl

/-- Every color-$c$ subdigraph is a spanning subdigraph of $D_5(m)$. -/
theorem colorDigraph_le_directedTorus5 (m : ℕ) (c : ZMod 5) :
    colorDigraph m c ≤ directedTorus5 m := by
  intro x y hxy
  exact (directedTorus5_adj x y).mpr
    ⟨directionSchedule (sigmaSum m x) (iotaRootFlat m x) c, hxy⟩

/-- The colored layer map $P_{t,c} : A_m \to A_m$, $P_{t,c}(w) = w + q_{d_t(w,c)}$
(`d5_odd.tex:132, 200`). -/
def layerMap (m : ℕ) (t : ZMod m) (c : ZMod 5) (w : RootFlat m) : RootFlat m :=
  w + qVec m (directionSchedule t w c)

theorem layerMap_apply (m : ℕ) (t : ZMod m) (c : ZMod 5) (w : RootFlat m) :
    layerMap m t c w = w + qVec m (directionSchedule t w c) := by rfl

/-- Translation $T_i : A_m \to A_m$, $T_i(w) = w + q_i$ (`d5_odd.tex:324`). -/
def rootTranslation (m : ℕ) (i : ZMod 5) (w : RootFlat m) : RootFlat m :=
  w + qVec m i

@[simp]
theorem rootTranslation_apply (m : ℕ) (i : ZMod 5) (w : RootFlat m) :
    rootTranslation m i w = w + qVec m i := by rfl

/-- Root-flat translation by an arbitrary vector $v \in A_m$: $T_v(w) = w + v$
(`d5_odd.tex:268`). -/
def rootTranslateBy {m : ℕ} (v w : RootFlat m) : RootFlat m :=
  w + v

@[simp]
theorem rootTranslateBy_apply {m : ℕ} (v w : RootFlat m) :
    rootTranslateBy v w = w + v := by rfl

/-- The non-constant layer map $P_c : A_m \to A_m$, $P_c(w) = w + q_{\Lambda_1(Z(w)-1)(c)}$
(`d5_odd.tex:258, 326`). -/
def nonConstLayerMap (m : ℕ) (c : ZMod 5) (w : RootFlat m) : RootFlat m :=
  w + qVec m (lambda1Fun (shiftedZeroSet w) c)

theorem nonConstLayerMap_apply (m : ℕ) (c : ZMod 5) (w : RootFlat m) :
    nonConstLayerMap m c w = w + qVec m (lambda1Fun (shiftedZeroSet w) c) := by rfl

/-- The color-0 non-constant layer map $P(w) = P_0(w) = w + q_{p(Z(w))}$
(`d5_odd.tex:284`). -/
def layerMapP (m : ℕ) (w : RootFlat m) : RootFlat m :=
  w + qVec m (selectorP (zeroSet w))

theorem layerMapP_apply (m : ℕ) (w : RootFlat m) :
    layerMapP m w = w + qVec m (selectorP (zeroSet w)) := by rfl

@[simp]
theorem nonConstLayerMap_zero_eq_layerMapP (m : ℕ) :
    nonConstLayerMap m 0 = layerMapP m := by
  funext w
  rw [nonConstLayerMap, layerMapP, shiftedZeroSet_def, selectorP_def]

/-- The $k$-step layer composition $P_{k-1,c} \circ \dots \circ P_{0,c} : A_m \to A_m$. -/
def layerMapIter (m : ℕ) (c : ZMod 5) : ℕ → RootFlat m → RootFlat m
  | 0, w => w
  | k + 1, w => layerMap m (k : ZMod m) c (layerMapIter m c k w)

@[simp]
theorem layerMapIter_zero (m : ℕ) (c : ZMod 5) (w : RootFlat m) :
    layerMapIter m c 0 w = w := by rfl

@[simp]
theorem layerMapIter_succ (m : ℕ) (c : ZMod 5) (k : ℕ) (w : RootFlat m) :
    layerMapIter m c (k + 1) w = layerMap m (k : ZMod m) c (layerMapIter m c k w) := by rfl

/-- The $m$-step return map $R_c = P_{m-1,c} \cdots P_{1,c} P_{0,c} : A_m \to A_m$
(`d5_odd.tex:136`). -/
def colorReturnMap (m : ℕ) (c : ZMod 5) (w : RootFlat m) : RootFlat m :=
  layerMapIter m c m w

theorem colorReturnMap_apply (m : ℕ) (c : ZMod 5) (w : RootFlat m) :
    colorReturnMap m c w = layerMapIter m c m w := by rfl

/-- Coordinate rotation $\rho_c : A_m \to A_m$, $(\rho_c w)_j = w_{j - c}$
(`d5_odd.tex:246-248`). -/
def coordRot (m : ℕ) (c : ZMod 5) : RootFlat m ≃+ RootFlat m where
  toFun w := ⟨fun j ↦ w.1 (j - c), by
    rw [mem_rootFlatSubgroup_iff, sigmaSum_def]
    have hbij : Function.Bijective (fun j : ZMod 5 ↦ j - c) := (Equiv.subRight c).bijective
    rw [Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl), ← sigmaSum_def]
    exact w.sigmaSum_coe⟩
  invFun w := ⟨fun j ↦ w.1 (j + c), by
    rw [mem_rootFlatSubgroup_iff, sigmaSum_def]
    have hbij : Function.Bijective (fun j : ZMod 5 ↦ j + c) := (Equiv.addRight c).bijective
    rw [Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl), ← sigmaSum_def]
    exact w.sigmaSum_coe⟩
  left_inv w := by ext j; simp
  right_inv w := by ext j; simp
  map_add' w₁ w₂ := by ext j; rfl

@[simp]
theorem coordRot_apply (m : ℕ) (c : ZMod 5) (w : RootFlat m) (j : ZMod 5) :
    (coordRot m c w : Vertex m) j = w.1 (j - c) := by rfl

@[simp]
theorem coordRot_symm_apply (m : ℕ) (c : ZMod 5) (w : RootFlat m) (j : ZMod 5) :
    ((coordRot m c).symm w : Vertex m) j = w.1 (j + c) := by rfl

/-- Zero-sets rotate by $Z(\rho_c w) = Z(w) + c$ (`d5_odd.tex:250`). -/
theorem zeroSet_coordRot {m : ℕ} (c : ZMod 5) (w : RootFlat m) :
    zeroSet (coordRot m c w) = shiftFinset (zeroSet w) c := by
  ext j
  simp [mem_zeroSet_iff, mem_shiftFinset_iff]

/-- Equation $(\mathrm{Rot})$ (`d5_odd.tex:253`): $\rho_c(q_i) = q_{i+c} - q_{4+c}$. -/
theorem coordRot_qVec (m : ℕ) (c i : ZMod 5) :
    coordRot m c (qVec m i) = qVec m (i + c) - qVec m (4 + c) := by
  ext j
  simp only [coordRot_apply, qVec_coe, AddSubgroup.coe_sub, Pi.sub_apply, stdBasis_apply,
    sub_eq_iff_eq_add]
  ring

/-- Equation $(P_c)$ (`d5_odd.tex:267-273`):
$P_c(\rho_c(w)) = \rho_c(P_0(w)) + q_{4+c} = T_{q_{4+c}}(\rho_c(P_0(w)))$. -/
theorem nonConstLayerMap_coordRot (m : ℕ) (c : ZMod 5) (w : RootFlat m) :
    nonConstLayerMap m c (coordRot m c w) =
      rootTranslateBy (qVec m (4 + c)) (coordRot m c (layerMapP m w)) := by
  have hshift : shiftedZeroSet (coordRot m c w) =
      shiftFinset (shiftFinset (zeroSet w) c) (-1) := by
    rw [shiftedZeroSet_def, zeroSet_coordRot]
  have hlam : lambda1Fun (shiftedZeroSet (coordRot m c w)) c = selectorP (zeroSet w) + c := by
    rw [hshift, lambda1Table_shift_sub_one]
  calc
    nonConstLayerMap m c (coordRot m c w)
        = coordRot m c w + qVec m (selectorP (zeroSet w) + c) := by
          simp [nonConstLayerMap, hlam]
    _ = coordRot m c w + (coordRot m c (qVec m (selectorP (zeroSet w))) + qVec m (4 + c)) := by
          rw [coordRot_qVec, sub_add_cancel]
    _ = rootTranslateBy (qVec m (4 + c)) (coordRot m c (layerMapP m w)) := by
          rw [rootTranslateBy, layerMapP, map_add, add_assoc]

/-- The normalized color-$c$ return map
$G_c(w) = T_{-3q_c + q_{c+3} + q_{c+4}}(P_c(w)) = P_c(w) - 3q_c + q_{c+3} + q_{c+4}$
(`d5_odd.tex:335`). -/
def normalizedColorReturn (m : ℕ) (c : ZMod 5) (w : RootFlat m) : RootFlat m :=
  nonConstLayerMap m c w + (-3 • qVec m c + qVec m (c + 3) + qVec m (c + 4))

theorem normalizedColorReturn_apply (m : ℕ) (c : ZMod 5) (w : RootFlat m) :
    normalizedColorReturn m c w =
      nonConstLayerMap m c w + (-3 • qVec m c + qVec m (c + 3) + qVec m (c + 4)) := by rfl

/-- The normalized color-0 return map $G(w) = G_0(w) = w - 3q_0 + q_3 + q_{p(Z(w))}$
(`d5_odd.tex:346`). -/
def normalizedReturnG (m : ℕ) (w : RootFlat m) : RootFlat m :=
  w + (-3 • qVec m 0 + qVec m 3 + qVec m (selectorP (zeroSet w)))

theorem normalizedReturnG_apply (m : ℕ) (w : RootFlat m) :
    normalizedReturnG m w =
      w + (-3 • qVec m 0 + qVec m 3 + qVec m (selectorP (zeroSet w))) := by rfl

@[simp]
theorem normalizedColorReturn_zero_eq_normalizedReturnG (m : ℕ) (w : RootFlat m) :
    normalizedColorReturn m 0 w = normalizedReturnG m w := by
  simp only [normalizedColorReturn, nonConstLayerMap_zero_eq_layerMapP, layerMapP,
    zero_add, qVec_four, add_zero, normalizedReturnG]
  abel

/-- Equation $(\mathrm{CG})$ (`d5_odd.tex:352`): $G_c(\rho_c(w)) = \rho_c(G_0(w))$. -/
theorem normalizedColorReturn_coordRot (m : ℕ) (c : ZMod 5) (w : RootFlat m) :
    normalizedColorReturn m c (coordRot m c w) =
      coordRot m c (normalizedReturnG m w) := by
  rw [← normalizedColorReturn_zero_eq_normalizedReturnG, normalizedColorReturn,
    nonConstLayerMap_coordRot, rootTranslateBy, normalizedColorReturn,
    nonConstLayerMap_zero_eq_layerMapP, map_add, map_add, map_add, map_zsmul,
    coordRot_qVec, coordRot_qVec, coordRot_qVec]
  simp only [zero_add, add_comm (3 : ZMod 5) c, add_comm (4 : ZMod 5) c]
  abel

/-- The constant base displacement $B = (-3, 0, 0, 1, 1) \in (\mathbb{Z}_m)^5$ in equation $(G_1)$
(`d5_odd.tex:359`). -/
def baseDispB (m : ℕ) : Vertex m :=
  mkVertex (-3) 0 0 1 1

/-- Coordinate equation $(G_1)$ (`d5_odd.tex:358-360`):
$G(w) = w + B + e_p$ where $p = p(Z(w))$ and $B = (-3, 0, 0, 1, 1)$. -/
theorem normalizedReturnG_coe (m : ℕ) (w : RootFlat m) :
    (normalizedReturnG m w : Vertex m) =
      w.1 + baseDispB m + stdBasis m (selectorP (zeroSet w)) := by
  unfold normalizedReturnG
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, qVec_coe,
    stdBasis_zero, stdBasis_three, stdBasis_four]
  apply vertex_ext <;>
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, baseDispB]
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat, mkVertex_zero, mkVertex_one,
      mkVertex_two, mkVertex_three, mkVertex_four]
    ring

/-- Coordinate displacement formulas $(G_2)$ (`d5_odd.tex:364-371`). -/
theorem normalizedReturnG_coords (m : ℕ) (w : RootFlat m) :
    let p := selectorP (zeroSet w)
    (normalizedReturnG m w).1 0 = w.1 0 - 3 + (if p = 0 then 1 else 0) ∧
    (normalizedReturnG m w).1 1 = w.1 1 + (if p = 1 then 1 else 0) ∧
    (normalizedReturnG m w).1 2 = w.1 2 + (if p = 2 then 1 else 0) ∧
    (normalizedReturnG m w).1 3 = w.1 3 + 1 + (if p = 3 then 1 else 0) ∧
    (normalizedReturnG m w).1 4 = w.1 4 + 1 + (if p = 4 then 1 else 0) := by
  dsimp only
  have hcoe := normalizedReturnG_coe m w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := congrFun hcoe 0
    simp only [Pi.add_apply, baseDispB, mkVertex_zero, stdBasis_apply,
      @eq_comm _ (0 : ZMod 5)] at h
    linear_combination h
  · have h := congrFun hcoe 1
    simpa [baseDispB, eq_comm] using h
  · have h := congrFun hcoe 2
    simpa [baseDispB, eq_comm] using h
  · have h := congrFun hcoe 3
    simpa [baseDispB, eq_comm, add_assoc] using h
  · have h := congrFun hcoe 4
    simpa [baseDispB, eq_comm, add_assoc] using h

/-! ### Explicit Single-Step Evaluations of $G$ for Each Selector $p \in \{0, 1, 2, 3, 4\}$ -/

private theorem eq_mkRootFlat_of_normalizedReturnG {m : ℕ} {w : RootFlat m} {p : ZMod 5}
    (hp : selectorP (zeroSet w) = p)
    {a₀ a₁ a₂ a₃ a₄ : ZMod m} {h : a₀ + a₁ + a₂ + a₃ + a₄ = 0}
    (h₀ : w.1 0 - 3 + stdBasis m p 0 = a₀)
    (h₁ : w.1 1 + stdBasis m p 1 = a₁)
    (h₂ : w.1 2 + stdBasis m p 2 = a₂)
    (h₃ : w.1 3 + 1 + stdBasis m p 3 = a₃)
    (h₄ : w.1 4 + 1 + stdBasis m p 4 = a₄) :
    normalizedReturnG m w = mkRootFlat a₀ a₁ a₂ a₃ a₄ h := by
  have hcoe := normalizedReturnG_coe m w
  rw [hp] at hcoe
  rw [eq_mkRootFlat_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have c := congrFun hcoe 0
    simp only [Pi.add_apply, baseDispB, mkVertex_zero] at c
    linear_combination c + h₀
  · have c := congrFun hcoe 1
    simp only [Pi.add_apply, baseDispB, mkVertex_one] at c
    linear_combination c + h₁
  · have c := congrFun hcoe 2
    simp only [Pi.add_apply, baseDispB, mkVertex_two] at c
    linear_combination c + h₂
  · have c := congrFun hcoe 3
    simp only [Pi.add_apply, baseDispB, mkVertex_three] at c
    linear_combination c + h₃
  · have c := congrFun hcoe 4
    simp only [Pi.add_apply, baseDispB, mkVertex_four] at c
    linear_combination c + h₄

theorem normalizedReturnG_of_selectorP_eq_zero {m : ℕ} {w : RootFlat m}
    (hp : selectorP (zeroSet w) = 0) :
    normalizedReturnG m w =
      mkRootFlat (w.1 0 - 2) (w.1 1) (w.1 2) (w.1 3 + 1) (w.1 4 + 1)
        (by linear_combination w.sum_coords) := by
  refine eq_mkRootFlat_of_normalizedReturnG hp ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stdBasis_zero, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four] <;>
    ring

theorem normalizedReturnG_of_selectorP_eq_one {m : ℕ} {w : RootFlat m}
    (hp : selectorP (zeroSet w) = 1) :
    normalizedReturnG m w =
      mkRootFlat (w.1 0 - 3) (w.1 1 + 1) (w.1 2) (w.1 3 + 1) (w.1 4 + 1)
        (by linear_combination w.sum_coords) := by
  refine eq_mkRootFlat_of_normalizedReturnG hp ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stdBasis_one, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four] <;>
    ring

theorem normalizedReturnG_of_selectorP_eq_two {m : ℕ} {w : RootFlat m}
    (hp : selectorP (zeroSet w) = 2) :
    normalizedReturnG m w =
      mkRootFlat (w.1 0 - 3) (w.1 1) (w.1 2 + 1) (w.1 3 + 1) (w.1 4 + 1)
        (by linear_combination w.sum_coords) := by
  refine eq_mkRootFlat_of_normalizedReturnG hp ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stdBasis_two, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four] <;>
    ring

theorem normalizedReturnG_of_selectorP_eq_three {m : ℕ} {w : RootFlat m}
    (hp : selectorP (zeroSet w) = 3) :
    normalizedReturnG m w =
      mkRootFlat (w.1 0 - 3) (w.1 1) (w.1 2) (w.1 3 + 2) (w.1 4 + 1)
        (by linear_combination w.sum_coords) := by
  refine eq_mkRootFlat_of_normalizedReturnG hp ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stdBasis_three, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four] <;>
    ring

theorem normalizedReturnG_of_selectorP_eq_four {m : ℕ} {w : RootFlat m}
    (hp : selectorP (zeroSet w) = 4) :
    normalizedReturnG m w =
      mkRootFlat (w.1 0 - 3) (w.1 1) (w.1 2) (w.1 3 + 1) (w.1 4 + 2)
        (by linear_combination w.sum_coords) := by
  refine eq_mkRootFlat_of_normalizedReturnG hp ?_ ?_ ?_ ?_ ?_ <;>
    simp only [stdBasis_four, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four] <;>
    ring

/-! ### Flight Iteration Lemmas for $p = 0$ and $p = 4$ Runs -/

/-- Flight Lemma A (`d5_odd.tex:454-460, 526-530`): a run of $r$ steps during which $w_2 \ne 0$,
$w_3 + j \ne 0$, and $w_4 + j \ne 0$ for all $0 \le j < r$ maintains selector $p = 0$ and shifts
$w$ to $(w_0 - 2r, w_1, w_2, w_3 + r, w_4 + r)$. -/
theorem iterate_normalizedReturnG_p0_of_w2_ne_zero {m : ℕ} (w : RootFlat m) (hw2 : w.1 2 ≠ 0) :
    ∀ (r : ℕ),
      (∀ j < r, w.1 3 + (j : ZMod m) ≠ 0) →
      (∀ j < r, w.1 4 + (j : ZMod m) ≠ 0) →
      ((normalizedReturnG m)^[r]) w =
        mkRootFlat (w.1 0 - 2 * (r : ZMod m)) (w.1 1) (w.1 2)
          (w.1 3 + (r : ZMod m)) (w.1 4 + (r : ZMod m))
          (by linear_combination w.sum_coords)
  | 0, _, _ => by
    rw [Function.iterate_zero_apply, eq_mkRootFlat_iff]
    refine ⟨by ring, rfl, rfl, by ring, by ring⟩
  | r + 1, hw3, hw4 => by
    have ih := iterate_normalizedReturnG_p0_of_w2_ne_zero w hw2 r
      (fun j hj ↦ hw3 j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hw4 j (Nat.lt_succ_of_lt hj))
    rw [Function.iterate_succ_apply', ih]
    set wr := mkRootFlat (w.1 0 - 2 * (r : ZMod m)) (w.1 1) (w.1 2)
      (w.1 3 + (r : ZMod m)) (w.1 4 + (r : ZMod m))
      (by linear_combination w.sum_coords)
    have hp : selectorP (zeroSet wr) = 0 :=
      selectorP_zeroSet_eq_zero_of_w2_w3_w4_ne_zero hw2
        (hw3 r (Nat.lt_succ_self r)) (hw4 r (Nat.lt_succ_self r))
    rw [normalizedReturnG_of_selectorP_eq_zero hp, mkRootFlat_eq_iff]
    dsimp only [wr]
    simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four, Nat.cast_add, Nat.cast_one]
    refine ⟨by ring, trivial, trivial, by ring, by ring⟩

/-- Flight Lemma B (`d5_odd.tex:693-697, 707-710`): a run of $r$ steps during which $w_1 = 0$,
$w_2 = 0$, and $w_3 + j \ne 0$ for all $0 \le j < r$ maintains selector $p = 4$ and shifts $w$
to $(w_0 - 3r, 0, 0, w_3 + r, w_4 + 2r)$. -/
theorem iterate_normalizedReturnG_p4_of_w1_w2_eq_zero {m : ℕ} (w : RootFlat m)
    (hw1 : w.1 1 = 0) (hw2 : w.1 2 = 0) :
    ∀ (r : ℕ),
      (∀ j < r, w.1 3 + (j : ZMod m) ≠ 0) →
      ((normalizedReturnG m)^[r]) w =
        mkRootFlat (w.1 0 - 3 * (r : ZMod m)) 0 0
          (w.1 3 + (r : ZMod m)) (w.1 4 + 2 * (r : ZMod m))
          (by
            have h := w.sum_coords
            rw [hw1, hw2] at h
            linear_combination h)
  | 0, _ => by
    rw [Function.iterate_zero_apply, eq_mkRootFlat_iff]
    refine ⟨by ring, hw1, hw2, by ring, by ring⟩
  | r + 1, hw3 => by
    have ih := iterate_normalizedReturnG_p4_of_w1_w2_eq_zero w hw1 hw2 r
      (fun j hj ↦ hw3 j (Nat.lt_succ_of_lt hj))
    rw [Function.iterate_succ_apply', ih]
    set wr := mkRootFlat (w.1 0 - 3 * (r : ZMod m)) 0 0
      (w.1 3 + (r : ZMod m)) (w.1 4 + 2 * (r : ZMod m))
      (by
        have h := w.sum_coords
        rw [hw1, hw2] at h
        linear_combination h)
    have hp : selectorP (zeroSet wr) = 4 :=
      selectorP_zeroSet_eq_four_of_w1_w2_eq_zero_w3_ne_zero rfl rfl (hw3 r (Nat.lt_succ_self r))
    rw [normalizedReturnG_of_selectorP_eq_four hp, mkRootFlat_eq_iff]
    dsimp only [wr]
    simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four, Nat.cast_add, Nat.cast_one]
    refine ⟨by ring, trivial, trivial, by ring, by ring⟩

/-- Flight Lemma C (`d5_odd.tex:645-648, 713-720`): a run of $r$ steps during which $w_1 \ne 0$,
$w_2 = 0$, $w_3 + j \ne 0$, and $w_4 + j \ne 0$ for all $0 \le j < r$ maintains selector $p = 0$
and shifts $w$ to $(w_0 - 2r, w_1, 0, w_3 + r, w_4 + r)$. -/
theorem iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero {m : ℕ} (w : RootFlat m)
    (hw1 : w.1 1 ≠ 0) (hw2 : w.1 2 = 0) :
    ∀ (r : ℕ),
      (∀ j < r, w.1 3 + (j : ZMod m) ≠ 0) →
      (∀ j < r, w.1 4 + (j : ZMod m) ≠ 0) →
      ((normalizedReturnG m)^[r]) w =
        mkRootFlat (w.1 0 - 2 * (r : ZMod m)) (w.1 1) 0
          (w.1 3 + (r : ZMod m)) (w.1 4 + (r : ZMod m))
          (by
            have h := w.sum_coords
            rw [hw2] at h
            linear_combination h)
  | 0, _, _ => by
    rw [Function.iterate_zero_apply, eq_mkRootFlat_iff]
    refine ⟨by ring, rfl, hw2, by ring, by ring⟩
  | r + 1, hw3, hw4 => by
    have ih := iterate_normalizedReturnG_p0_of_w1_ne_zero_w2_eq_zero w hw1 hw2 r
      (fun j hj ↦ hw3 j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hw4 j (Nat.lt_succ_of_lt hj))
    rw [Function.iterate_succ_apply', ih]
    set wr := mkRootFlat (w.1 0 - 2 * (r : ZMod m)) (w.1 1) 0
      (w.1 3 + (r : ZMod m)) (w.1 4 + (r : ZMod m))
      (by
        have h := w.sum_coords
        rw [hw2] at h
        linear_combination h)
    have hp : selectorP (zeroSet wr) = 0 :=
      selectorP_zeroSet_eq_zero_of_w1_w3_w4_ne_zero_w2_eq_zero hw1 rfl
        (hw3 r (Nat.lt_succ_self r)) (hw4 r (Nat.lt_succ_self r))
    rw [normalizedReturnG_of_selectorP_eq_zero hp, mkRootFlat_eq_iff]
    dsimp only [wr]
    simp only [mkRootFlat_coe, mkVertex_zero, mkVertex_one, mkVertex_two, mkVertex_three,
      mkVertex_four, Nat.cast_add, Nat.cast_one]
    refine ⟨by ring, trivial, trivial, by ring, by ring⟩

/-! ### Single-Cycle Predicate on a Finite Type -/

/-- A map $F : X \to X$ on a finite set $X$ is a single $|X|$-cycle if $|X| \ne 0$ and there is a
cyclic enumeration $e : \mathbb{Z}_{|X|} \simeq X$ such that $F(e(r)) = e(r + 1)$ for all
$r \in \mathbb{Z}_{|X|}$ (`d5_odd.tex:141, 863, 895-898`). -/
def IsSingleCycle {X : Type*} [Fintype X] (F : X → X) : Prop :=
  ∃ (_ : NeZero (Fintype.card X)) (e : ZMod (Fintype.card X) ≃ X),
    ∀ r : ZMod (Fintype.card X), F (e r) = e (r + 1)

theorem isSingleCycle_iff {X : Type*} [Fintype X] (F : X → X) :
    IsSingleCycle F ↔
      ∃ (_ : NeZero (Fintype.card X)) (e : ZMod (Fintype.card X) ≃ X),
        ∀ r : ZMod (Fintype.card X), F (e r) = e (r + 1) := by rfl

theorem IsSingleCycle.neZero_card {X : Type*} [Fintype X] {F : X → X}
    (hF : IsSingleCycle F) : NeZero (Fintype.card X) := hF.1

theorem IsSingleCycle.iterate_apply {X : Type*} [Fintype X] {F : X → X}
    {e : ZMod (Fintype.card X) ≃ X}
    (he : ∀ r : ZMod (Fintype.card X), F (e r) = e (r + 1))
    (r : ZMod (Fintype.card X)) (k : ℕ) :
    (F^[k]) (e r) = e (r + (k : ZMod (Fintype.card X))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, he, Nat.cast_add, Nat.cast_one, add_assoc]

theorem IsSingleCycle.bijective {X : Type*} [Fintype X] {F : X → X}
    (hF : IsSingleCycle F) : Function.Bijective F := by
  obtain ⟨_, e, he⟩ := hF
  have hEq : F = e.symm.trans ((Equiv.addRight (1 : ZMod (Fintype.card X))).trans e) := by
    funext x
    change F x = e (e.symm x + 1)
    rw [← he, Equiv.apply_symm_apply]
  rw [hEq]
  exact (e.symm.trans ((Equiv.addRight 1).trans e)).bijective

private lemma zmodEquivCast_add_one {a b : ℕ} (h : a = b) (r : ZMod a) :
    Equiv.cast (congrArg ZMod h) (r + 1) = Equiv.cast (congrArg ZMod h) r + 1 := by
  subst h
  rfl

/-- Conjugacy invariance of `IsSingleCycle`: if $\varphi : X \simeq Y$ intertwines $F : X \to X$
and $G : Y \to Y$ via $G \circ \varphi = \varphi \circ F$, then $F$ is a single cycle on $X$ if
and only if $G$ is a single cycle on $Y$. -/
theorem isSingleCycle_conj_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {F : X → X} {G : Y → Y} (φ : X ≃ Y) (hconj : ∀ x : X, G (φ x) = φ (F x)) :
    IsSingleCycle G ↔ IsSingleCycle F := by
  have hcard : Fintype.card X = Fintype.card Y := Fintype.card_congr φ
  constructor
  · rintro ⟨hnez, e, he⟩
    have hnezX : NeZero (Fintype.card X) := by rwa [hcard]
    let castEquiv : ZMod (Fintype.card X) ≃ ZMod (Fintype.card Y) :=
      Equiv.cast (congrArg ZMod hcard)
    refine ⟨hnezX, castEquiv.trans (e.trans φ.symm), fun r ↦ ?_⟩
    simp only [Equiv.trans_apply]
    apply φ.injective
    rw [← hconj, φ.apply_symm_apply, φ.apply_symm_apply, he, zmodEquivCast_add_one hcard r]
  · rintro ⟨hnez, e, he⟩
    have hnezY : NeZero (Fintype.card Y) := by rwa [← hcard]
    let castEquiv : ZMod (Fintype.card Y) ≃ ZMod (Fintype.card X) :=
      Equiv.cast (congrArg ZMod hcard.symm)
    refine ⟨hnezY, castEquiv.trans (e.trans φ), fun r ↦ ?_⟩
    simp only [Equiv.trans_apply, hconj, he]
    rw [zmodEquivCast_add_one hcard.symm r]

/-- A functional subdigraph `⟨fun x y ↦ y = F x⟩` has a directed Hamilton cycle if and only if
$F$ is a single cycle on $X$. -/
theorem hasDirectedHamiltonCycle_functionalDigraph_iff {X : Type*} [Fintype X] (F : X → X) :
    (⟨fun x y ↦ y = F x⟩ : Digraph X).HasDirectedHamiltonCycle ↔ IsSingleCycle F := by
  rw [Digraph.hasDirectedHamiltonCycle_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    have hpos : 0 < Fintype.card X := by
      by_contra h
      have hfin : Finite (ZMod (Fintype.card X)) := Finite.of_equiv X ψ.symm
      rw [show Fintype.card X = 0 by omega] at hfin
      exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ) hfin
    exact ⟨⟨hpos.ne'⟩, ψ, fun r ↦ (hψ r).symm⟩
  · rintro ⟨_, ψ, hψ⟩
    exact ⟨ψ, fun r ↦ (hψ r).symm⟩

/-! ### Section 7: The $p = 2$ Return Section $\Sigma$ -/

/-- A point $w(a,b) = (0, a, b, 0, -a-b) \in A_m$ (`d5_odd.tex:380`). -/
def sectionPoint (m : ℕ) (a b : ZMod m) : RootFlat m :=
  mkRootFlat 0 a b 0 (-a - b) (by ring)

@[simp] theorem sectionPoint_zero (m : ℕ) (a b : ZMod m) :
    (sectionPoint m a b).1 0 = 0 := by rfl
@[simp] theorem sectionPoint_one (m : ℕ) (a b : ZMod m) :
    (sectionPoint m a b).1 1 = a := by rfl
@[simp] theorem sectionPoint_two (m : ℕ) (a b : ZMod m) :
    (sectionPoint m a b).1 2 = b := by rfl
@[simp] theorem sectionPoint_three (m : ℕ) (a b : ZMod m) :
    (sectionPoint m a b).1 3 = 0 := by rfl
@[simp] theorem sectionPoint_four (m : ℕ) (a b : ZMod m) :
    (sectionPoint m a b).1 4 = -a - b := by rfl

theorem sectionPoint_inj {m : ℕ} {a₁ b₁ a₂ b₂ : ZMod m}
    (h : sectionPoint m a₁ b₁ = sectionPoint m a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg (fun w : RootFlat m ↦ w.1 1) h
  · simpa using congrArg (fun w : RootFlat m ↦ w.1 2) h

/-- Membership in the $p = 2$ return section $\Sigma = \{w \in A_m : p(Z(w)) = 2\}$
(`d5_odd.tex:377`). -/
def inSectionSigma {m : ℕ} (w : RootFlat m) : Prop :=
  selectorP (zeroSet w) = 2

/-- Characterization of $\Sigma$ (`d5_odd.tex:377-382`):
$w \in \Sigma \iff w_0 = 0 \land w_3 = 0 \land w_4 \ne 0$. -/
theorem inSectionSigma_iff {m : ℕ} (w : RootFlat m) :
    inSectionSigma w ↔ w.1 0 = 0 ∧ w.1 3 = 0 ∧ w.1 4 ≠ 0 :=
  selectorP_zeroSet_eq_two_iff w

/-- Every element of $\Sigma$ has the form $w(a,b)$ with $a = w_1, b = w_2, a + b \ne 0$
(`d5_odd.tex:380-382`). -/
theorem eq_sectionPoint_of_inSectionSigma {m : ℕ} {w : RootFlat m} (hw : inSectionSigma w) :
    w = sectionPoint m (w.1 1) (w.1 2) ∧ w.1 1 + w.1 2 ≠ 0 := by
  rcases (inSectionSigma_iff w).mp hw with ⟨hw0, hw3, hw4⟩
  have h4 : w.1 4 = -w.1 1 - w.1 2 := by
    have hsum := w.sum_coords
    rw [hw0, hw3] at hsum
    linear_combination hsum
  refine ⟨?_, ?_⟩
  · rw [sectionPoint, eq_mkRootFlat_iff]
    exact ⟨hw0, rfl, rfl, hw3, h4⟩
  · intro hab
    apply hw4
    linear_combination h4 - hab

/-- A point $w(a,b)$ lies in $\Sigma$ if and only if $a + b \ne 0$ (`d5_odd.tex:380-382`). -/
theorem inSectionSigma_sectionPoint_iff {m : ℕ} (a b : ZMod m) :
    inSectionSigma (sectionPoint m a b) ↔ a + b ≠ 0 := by
  rw [inSectionSigma_iff, sectionPoint_zero, sectionPoint_three, sectionPoint_four]
  have h : -a - b = -(a + b) := by ring
  rw [h, neg_ne_zero]
  simp

/-- Predicate stating that $w' \in \Sigma$ is the first return of $w$ to $\Sigma$ under $G$ at
positive step $\ell > 0$: $G^\ell(w) = w'$, $w' \in \Sigma$, and $G^t(w) \notin \Sigma$ for all
$0 < t < \ell$ (`d5_odd.tex:392-395`). -/
def IsFirstReturnToSigma {m : ℕ} (w w' : RootFlat m) (ℓ : ℕ) : Prop :=
  0 < ℓ ∧
  (normalizedReturnG m)^[ℓ] w = w' ∧
  inSectionSigma w' ∧
  ∀ t : ℕ, 0 < t → t < ℓ → ¬ inSectionSigma ((normalizedReturnG m)^[t] w)

theorem isFirstReturnToSigma_iff {m : ℕ} (w w' : RootFlat m) (ℓ : ℕ) :
    IsFirstReturnToSigma w w' ℓ ↔
      0 < ℓ ∧
      (normalizedReturnG m)^[ℓ] w = w' ∧
      inSectionSigma w' ∧
      ∀ t : ℕ, 0 < t → t < ℓ → ¬ inSectionSigma ((normalizedReturnG m)^[t] w) := by rfl

end Papers.arxiv_2604_27140
