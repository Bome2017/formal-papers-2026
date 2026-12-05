module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.BochnerEvolution

/-!
# PDE Solution Spaces and Solution Predicates

Constructs the canonical paper solution spaces
$L^2(0,T; H^2_{1/a}(0,1)) \cap H^1(0,T; H^1_{1/a}(0,1))$,
$H^1(0,T; L^2_{1/a}(0,1)) \cap L^2(0,T; H^1_{1/a}(0,1))$, and
$C([0,T]; L^2_{1/a}(0,1)) \cap L^2(0,T; H^1_{1/a}(0,1))$, together with public rewrite APIs and
the strong, weak, adjoint, and viscous Hamilton-Jacobi solution predicates for
`arXiv:2603.09509`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal Topology InnerProductSpace Distributions

section SolutionSpaces

open TauCeti.PDE

/-- Strong solution space $L^2(0,T; H^2_{1/a}(0,1)) \cap H^1(0,T; H^1_{1/a}(0,1))$. -/
structure SpaceTimeH2H1 {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ) where
  /-- Spatial $H^2_{1/a}(0,1)$ component in $L^2(0,T; H^2_{1/a}(0,1))$. -/
  uH2 : Lp (H2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))
  /-- Temporal $H^1(0,T; H^1_{1/a}(0,1))$ component. -/
  uW1 : @BochnerW1p T 2 _ (H1InvWeight a) _ _ (H1InvWeight.completeSpace ha)
  compat : H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) uH2 =
    @bochnerW1pValue T 2 _ (H1InvWeight a) _ _ (H1InvWeight.completeSpace ha) uW1

namespace SpaceTimeH2H1

variable {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}

@[ext]
theorem ext {u v : SpaceTimeH2H1 ha T} (h1 : u.uH2 = v.uH2) (h2 : u.uW1 = v.uW1) : u = v := by
  cases u; cases v; simp only [mk.injEq]; exact ⟨h1, h2⟩

instance : Zero (SpaceTimeH2H1 ha T) :=
  ⟨⟨0, by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha; exact 0, by
    have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
    rw [map_zero, bochnerW1pValue_zero]⟩⟩

instance : Add (SpaceTimeH2H1 ha T) :=
  ⟨fun u v ↦ ⟨u.uH2 + v.uH2,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha; exact u.uW1 + v.uW1,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
       rw [map_add, u.compat, v.compat, bochnerW1pValue_add]⟩⟩

instance : Neg (SpaceTimeH2H1 ha T) :=
  ⟨fun u ↦ ⟨-u.uH2,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha; exact -u.uW1,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
       rw [map_neg, u.compat, bochnerW1pValue_neg]⟩⟩

instance : Sub (SpaceTimeH2H1 ha T) :=
  ⟨fun u v ↦ ⟨u.uH2 - v.uH2,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha; exact u.uW1 - v.uW1,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
       rw [map_sub, u.compat, v.compat, bochnerW1pValue_sub]⟩⟩

instance : SMul ℝ (SpaceTimeH2H1 ha T) :=
  ⟨fun c u ↦ ⟨c • u.uH2,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha; exact c • u.uW1,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
       rw [map_smul, u.compat, bochnerW1pValue_smul]⟩⟩

instance : SMul ℕ (SpaceTimeH2H1 ha T) :=
  ⟨fun n u ↦ ⟨n • u.uH2,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha; exact n • u.uW1,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
       rw [map_nsmul, u.compat, bochnerW1pValue_nsmul]⟩⟩

instance : SMul ℤ (SpaceTimeH2H1 ha T) :=
  ⟨fun z u ↦ ⟨z • u.uH2,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha; exact z • u.uW1,
    by have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
       rw [map_zsmul, u.compat, bochnerW1pValue_zsmul]⟩⟩

instance : AddCommGroup (SpaceTimeH2H1 ha T) := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  exact Function.Injective.addCommGroup
    (fun u : SpaceTimeH2H1 ha T ↦ (u.uH2, u.uW1))
    (fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (SpaceTimeH2H1 ha T) := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  let f : SpaceTimeH2H1 ha T →+
      Lp (H2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) ×
        BochnerW1p T 2 (H1InvWeight a) :=
    { toFun := fun u ↦ (u.uH2, u.uW1)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact Function.Injective.module ℝ f
    (fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

@[simp] theorem zero_uH2 : (0 : SpaceTimeH2H1 ha T).uH2 = 0 := rfl
@[simp] theorem zero_uW1 : (0 : SpaceTimeH2H1 ha T).uW1 = 0 := rfl
@[simp] theorem add_uH2 (u v : SpaceTimeH2H1 ha T) : (u + v).uH2 = u.uH2 + v.uH2 := rfl
@[simp] theorem add_uW1 (u v : SpaceTimeH2H1 ha T) : (u + v).uW1 = u.uW1 + v.uW1 := rfl
@[simp] theorem sub_uH2 (u v : SpaceTimeH2H1 ha T) : (u - v).uH2 = u.uH2 - v.uH2 := rfl
@[simp] theorem sub_uW1 (u v : SpaceTimeH2H1 ha T) : (u - v).uW1 = u.uW1 - v.uW1 := rfl
@[simp] theorem neg_uH2 (u : SpaceTimeH2H1 ha T) : (-u).uH2 = -u.uH2 := rfl
@[simp] theorem neg_uW1 (u : SpaceTimeH2H1 ha T) : (-u).uW1 = -u.uW1 := rfl
@[simp] theorem smul_uH2 (c : ℝ) (u : SpaceTimeH2H1 ha T) : (c • u).uH2 = c • u.uH2 := rfl
@[simp] theorem smul_uW1 (c : ℝ) (u : SpaceTimeH2H1 ha T) : (c • u).uW1 = c • u.uW1 := rfl

/-- Underlying $H^1(0,T; L^2_{1/a}(0,1))$ trajectory. -/
def toW1L2 (u : SpaceTimeH2H1 ha T) : BochnerW1p T 2 (L2InvWeight a) :=
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  bochnerW1pMapL T H1InvWeight.toL2InvL u.uW1

theorem toW1L2_def (u : SpaceTimeH2H1 ha T) :
    u.toW1L2 =
      @bochnerW1pMapL (H1InvWeight a) (L2InvWeight a) _ _
        (H1InvWeight.completeSpace ha) _ _ _ T H1InvWeight.toL2InvL u.uW1 := by
  unfold toW1L2; rfl

/-- Underlying $H^1(0,T; L^2(0,1))$ spatial-derivative trajectory $u_x$. -/
def toW1Deriv (u : SpaceTimeH2H1 ha T) :
    BochnerW1p T 2 (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  bochnerW1pMapL T H1InvWeight.derivL u.uW1

theorem toW1Deriv_def (u : SpaceTimeH2H1 ha T) :
    u.toW1Deriv =
      @bochnerW1pMapL (H1InvWeight a) (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) _ _
        (H1InvWeight.completeSpace ha) _ _ _ T H1InvWeight.derivL u.uW1 := by
  unfold toW1Deriv; rfl

/-- Value field in $L^2(0,T; L^2_{1/a}(0,1))$. -/
def valueL2 (u : SpaceTimeH2H1 ha T) : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  bochnerW1pValue u.toW1L2

theorem valueL2_def (u : SpaceTimeH2H1 ha T) : u.valueL2 = bochnerW1pValue u.toW1L2 := by
  unfold valueL2; rfl

/-- Spatial derivative field $u_x \in L^2(0,T; L^2(0,1))$. -/
def derivLp (u : SpaceTimeH2H1 ha T) :
    Lp (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  bochnerW1pValue u.toW1Deriv

theorem derivLp_def (u : SpaceTimeH2H1 ha T) : u.derivLp = bochnerW1pValue u.toW1Deriv := by
  unfold derivLp; rfl

/-- Weighted second derivative field $a u_{xx} \in L^2(0,T; L^2_{1/a}(0,1))$. -/
def aSecondDerivLp (u : SpaceTimeH2H1 ha T) :
    Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  H2InvWeight.aSecondDerivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH2

theorem aSecondDerivLp_def (u : SpaceTimeH2H1 ha T) :
    u.aSecondDerivLp =
      H2InvWeight.aSecondDerivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH2 := by
  unfold aSecondDerivLp; rfl

/-- Time derivative field $u_t \in L^2(0,T; H^1_{1/a}(0,1))$. -/
def timeDerivH1 (u : SpaceTimeH2H1 ha T) :
    Lp (H1InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  bochnerW1pDeriv u.uW1

theorem timeDerivH1_def (u : SpaceTimeH2H1 ha T) :
    u.timeDerivH1 =
      @bochnerW1pDeriv T 2 _ (H1InvWeight a) _ _ (H1InvWeight.completeSpace ha) u.uW1 := by
  unfold timeDerivH1; rfl

/-- Time derivative field $u_t \in L^2(0,T; L^2_{1/a}(0,1))$. -/
def timeDerivL2 (u : SpaceTimeH2H1 ha T) :
    Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  bochnerW1pDeriv u.toW1L2

theorem timeDerivL2_def (u : SpaceTimeH2H1 ha T) :
    u.timeDerivL2 = bochnerW1pDeriv u.toW1L2 := by
  unfold timeDerivL2; rfl

/-- Mixed derivative field $u_{tx} \in L^2(0,T; L^2(0,1))$. -/
def timeDerivDeriv (u : SpaceTimeH2H1 ha T) :
    Lp (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  bochnerW1pDeriv u.toW1Deriv

theorem timeDerivDeriv_def (u : SpaceTimeH2H1 ha T) :
    u.timeDerivDeriv = bochnerW1pDeriv u.toW1Deriv := by
  unfold timeDerivDeriv; rfl

/-- Continuous $H^1_{1/a}(0,1)$ slice $u(\cdot, t)$ for $t \in [0, T]$. -/
def atH1 (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) : H1InvWeight a :=
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  bochnerRep hT u.uW1 t

theorem atH1_def (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    u.atH1 hT t =
      @bochnerRep T (H1InvWeight a) _ _ (H1InvWeight.completeSpace ha) hT u.uW1 t := by
  unfold atH1; rfl

/-- Continuous $L^2_{1/a}(0,1)$ slice $u(\cdot, t)$ for $t \in [0, T]$. -/
def atL2 (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) : L2InvWeight a :=
  (u.atH1 hT t).toL2Inv

theorem atL2_def (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    u.atL2 hT t = (u.atH1 hT t).toL2Inv := by
  unfold atL2; rfl

/-- Continuous $L^2(0,1)$ spatial-derivative slice $u_x(\cdot, t)$ for $t \in [0, T]$. -/
def atDeriv (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (u.atH1 hT t).deriv

theorem atDeriv_def (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    u.atDeriv hT t = (u.atH1 hT t).deriv := by
  unfold atDeriv; rfl

theorem atL2_eq_bochnerRep (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    u.atL2 hT t = bochnerRep hT u.toW1L2 t := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  unfold atL2 atH1 toW1L2; rw [bochnerRep_mapL, H1InvWeight.toL2InvL_apply]

theorem atDeriv_eq_bochnerRep (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    u.atDeriv hT t = bochnerRep hT u.toW1Deriv t := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  unfold atDeriv atH1 toW1Deriv; rw [bochnerRep_mapL, H1InvWeight.derivL_apply]

@[simp] theorem toW1L2_zero : (0 : SpaceTimeH2H1 ha T).toW1L2 = 0 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  change bochnerW1pMapL T H1InvWeight.toL2InvL (0 : SpaceTimeH2H1 ha T).uW1 = 0
  have h : (0 : SpaceTimeH2H1 ha T).uW1 = 0 := rfl
  simp only [h, map_zero]

@[simp] theorem toW1L2_add (u v : SpaceTimeH2H1 ha T) : (u + v).toW1L2 = u.toW1L2 + v.toW1L2 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  change bochnerW1pMapL T H1InvWeight.toL2InvL (u + v).uW1 =
    bochnerW1pMapL T H1InvWeight.toL2InvL u.uW1 + bochnerW1pMapL T H1InvWeight.toL2InvL v.uW1
  have h : (u + v).uW1 = u.uW1 + v.uW1 := rfl
  simp only [h, map_add]

@[simp] theorem toW1L2_neg (u : SpaceTimeH2H1 ha T) : (-u).toW1L2 = -u.toW1L2 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  change bochnerW1pMapL T H1InvWeight.toL2InvL (-u).uW1 =
    -bochnerW1pMapL T H1InvWeight.toL2InvL u.uW1
  have h : (-u).uW1 = -u.uW1 := rfl
  simp only [h, map_neg]

@[simp] theorem toW1L2_sub (u v : SpaceTimeH2H1 ha T) : (u - v).toW1L2 = u.toW1L2 - v.toW1L2 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  change bochnerW1pMapL T H1InvWeight.toL2InvL (u - v).uW1 =
    bochnerW1pMapL T H1InvWeight.toL2InvL u.uW1 - bochnerW1pMapL T H1InvWeight.toL2InvL v.uW1
  have h : (u - v).uW1 = u.uW1 - v.uW1 := rfl
  simp only [h, map_sub]

@[simp] theorem toW1L2_smul (c : ℝ) (u : SpaceTimeH2H1 ha T) :
    (c • u).toW1L2 = c • u.toW1L2 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  change bochnerW1pMapL T H1InvWeight.toL2InvL (c • u).uW1 =
    c • bochnerW1pMapL T H1InvWeight.toL2InvL u.uW1
  have h : (c • u).uW1 = c • u.uW1 := rfl
  simp only [h, map_smul]

@[simp] theorem toW1Deriv_zero : (0 : SpaceTimeH2H1 ha T).toW1Deriv = 0 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  change bochnerW1pMapL T H1InvWeight.derivL (0 : SpaceTimeH2H1 ha T).uW1 = 0
  have h : (0 : SpaceTimeH2H1 ha T).uW1 = 0 := rfl
  simp only [h, map_zero]

@[simp] theorem toW1Deriv_add (u v : SpaceTimeH2H1 ha T) :
    (u + v).toW1Deriv = u.toW1Deriv + v.toW1Deriv := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  change bochnerW1pMapL T H1InvWeight.derivL (u + v).uW1 =
    bochnerW1pMapL T H1InvWeight.derivL u.uW1 + bochnerW1pMapL T H1InvWeight.derivL v.uW1
  have h : (u + v).uW1 = u.uW1 + v.uW1 := rfl
  simp only [h, map_add]

@[simp] theorem toW1Deriv_neg (u : SpaceTimeH2H1 ha T) : (-u).toW1Deriv = -u.toW1Deriv := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  change bochnerW1pMapL T H1InvWeight.derivL (-u).uW1 = -bochnerW1pMapL T H1InvWeight.derivL u.uW1
  have h : (-u).uW1 = -u.uW1 := rfl
  simp only [h, map_neg]

@[simp] theorem toW1Deriv_sub (u v : SpaceTimeH2H1 ha T) :
    (u - v).toW1Deriv = u.toW1Deriv - v.toW1Deriv := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  change bochnerW1pMapL T H1InvWeight.derivL (u - v).uW1 =
    bochnerW1pMapL T H1InvWeight.derivL u.uW1 - bochnerW1pMapL T H1InvWeight.derivL v.uW1
  have h : (u - v).uW1 = u.uW1 - v.uW1 := rfl
  simp only [h, map_sub]

@[simp] theorem toW1Deriv_smul (c : ℝ) (u : SpaceTimeH2H1 ha T) :
    (c • u).toW1Deriv = c • u.toW1Deriv := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  change bochnerW1pMapL T H1InvWeight.derivL (c • u).uW1 =
    c • bochnerW1pMapL T H1InvWeight.derivL u.uW1
  have h : (c • u).uW1 = c • u.uW1 := rfl
  simp only [h, map_smul]

@[simp] theorem valueL2_zero : (0 : SpaceTimeH2H1 ha T).valueL2 = 0 := by
  simp only [valueL2_def, toW1L2_zero, bochnerW1pValue_zero]
@[simp] theorem valueL2_add (u v : SpaceTimeH2H1 ha T) :
    (u + v).valueL2 = u.valueL2 + v.valueL2 := by
  simp only [valueL2_def, toW1L2_add, bochnerW1pValue_add]
@[simp] theorem valueL2_neg (u : SpaceTimeH2H1 ha T) : (-u).valueL2 = -u.valueL2 := by
  simp only [valueL2_def, toW1L2_neg, bochnerW1pValue_neg]
@[simp] theorem valueL2_sub (u v : SpaceTimeH2H1 ha T) :
    (u - v).valueL2 = u.valueL2 - v.valueL2 := by
  simp only [valueL2_def, toW1L2_sub, bochnerW1pValue_sub]
@[simp] theorem valueL2_smul (c : ℝ) (u : SpaceTimeH2H1 ha T) :
    (c • u).valueL2 = c • u.valueL2 := by
  simp only [valueL2_def, toW1L2_smul, bochnerW1pValue_smul]

@[simp] theorem derivLp_zero : (0 : SpaceTimeH2H1 ha T).derivLp = 0 := by
  simp only [derivLp_def, toW1Deriv_zero, bochnerW1pValue_zero]
@[simp] theorem derivLp_add (u v : SpaceTimeH2H1 ha T) :
    (u + v).derivLp = u.derivLp + v.derivLp := by
  simp only [derivLp_def, toW1Deriv_add, bochnerW1pValue_add]
@[simp] theorem derivLp_neg (u : SpaceTimeH2H1 ha T) : (-u).derivLp = -u.derivLp := by
  simp only [derivLp_def, toW1Deriv_neg, bochnerW1pValue_neg]
@[simp] theorem derivLp_sub (u v : SpaceTimeH2H1 ha T) :
    (u - v).derivLp = u.derivLp - v.derivLp := by
  simp only [derivLp_def, toW1Deriv_sub, bochnerW1pValue_sub]
@[simp] theorem derivLp_smul (c : ℝ) (u : SpaceTimeH2H1 ha T) :
    (c • u).derivLp = c • u.derivLp := by
  simp only [derivLp_def, toW1Deriv_smul, bochnerW1pValue_smul]

@[simp] theorem aSecondDerivLp_zero : (0 : SpaceTimeH2H1 ha T).aSecondDerivLp = 0 := by
  unfold aSecondDerivLp; rw [zero_uH2, map_zero]
@[simp] theorem aSecondDerivLp_add (u v : SpaceTimeH2H1 ha T) :
    (u + v).aSecondDerivLp = u.aSecondDerivLp + v.aSecondDerivLp := by
  unfold aSecondDerivLp; rw [add_uH2, map_add]
@[simp] theorem aSecondDerivLp_neg (u : SpaceTimeH2H1 ha T) :
    (-u).aSecondDerivLp = -u.aSecondDerivLp := by
  unfold aSecondDerivLp; rw [neg_uH2, map_neg]
@[simp] theorem aSecondDerivLp_sub (u v : SpaceTimeH2H1 ha T) :
    (u - v).aSecondDerivLp = u.aSecondDerivLp - v.aSecondDerivLp := by
  unfold aSecondDerivLp; rw [sub_uH2, map_sub]
@[simp] theorem aSecondDerivLp_smul (c : ℝ) (u : SpaceTimeH2H1 ha T) :
    (c • u).aSecondDerivLp = c • u.aSecondDerivLp := by
  unfold aSecondDerivLp; rw [smul_uH2, map_smul]

@[simp] theorem timeDerivL2_zero : (0 : SpaceTimeH2H1 ha T).timeDerivL2 = 0 := by
  simp only [timeDerivL2_def, toW1L2_zero, bochnerW1pDeriv_zero]
@[simp] theorem timeDerivL2_add (u v : SpaceTimeH2H1 ha T) :
    (u + v).timeDerivL2 = u.timeDerivL2 + v.timeDerivL2 := by
  simp only [timeDerivL2_def, toW1L2_add, bochnerW1pDeriv_add]
@[simp] theorem timeDerivL2_neg (u : SpaceTimeH2H1 ha T) : (-u).timeDerivL2 = -u.timeDerivL2 := by
  simp only [timeDerivL2_def, toW1L2_neg, bochnerW1pDeriv_neg]
@[simp] theorem timeDerivL2_sub (u v : SpaceTimeH2H1 ha T) :
    (u - v).timeDerivL2 = u.timeDerivL2 - v.timeDerivL2 := by
  simp only [timeDerivL2_def, toW1L2_sub, bochnerW1pDeriv_sub]
@[simp] theorem timeDerivL2_smul (c : ℝ) (u : SpaceTimeH2H1 ha T) :
    (c • u).timeDerivL2 = c • u.timeDerivL2 := by
  simp only [timeDerivL2_def, toW1L2_smul, bochnerW1pDeriv_smul]

@[simp] theorem timeDerivDeriv_zero : (0 : SpaceTimeH2H1 ha T).timeDerivDeriv = 0 := by
  simp only [timeDerivDeriv_def, toW1Deriv_zero, bochnerW1pDeriv_zero]
@[simp] theorem timeDerivDeriv_add (u v : SpaceTimeH2H1 ha T) :
    (u + v).timeDerivDeriv = u.timeDerivDeriv + v.timeDerivDeriv := by
  simp only [timeDerivDeriv_def, toW1Deriv_add, bochnerW1pDeriv_add]
@[simp] theorem timeDerivDeriv_neg (u : SpaceTimeH2H1 ha T) :
    (-u).timeDerivDeriv = -u.timeDerivDeriv := by
  simp only [timeDerivDeriv_def, toW1Deriv_neg, bochnerW1pDeriv_neg]
@[simp] theorem timeDerivDeriv_sub (u v : SpaceTimeH2H1 ha T) :
    (u - v).timeDerivDeriv = u.timeDerivDeriv - v.timeDerivDeriv := by
  simp only [timeDerivDeriv_def, toW1Deriv_sub, bochnerW1pDeriv_sub]
@[simp] theorem timeDerivDeriv_smul (c : ℝ) (u : SpaceTimeH2H1 ha T) :
    (c • u).timeDerivDeriv = c • u.timeDerivDeriv := by
  simp only [timeDerivDeriv_def, toW1Deriv_smul, bochnerW1pDeriv_smul]

@[simp] theorem atH1_zero (hT : 0 < T) (t : Set.Icc (0 : ℝ) T) :
    (0 : SpaceTimeH2H1 ha T).atH1 hT t = 0 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  unfold atH1; rw [zero_uW1, bochnerRep_zero]; rfl
@[simp] theorem atH1_add (hT : 0 < T) (u v : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (u + v).atH1 hT t = u.atH1 hT t + v.atH1 hT t := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  unfold atH1; rw [add_uW1, bochnerRep_add]; rfl
@[simp] theorem atH1_neg (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (-u).atH1 hT t = -u.atH1 hT t := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  unfold atH1; rw [neg_uW1, bochnerRep_neg]; rfl
@[simp] theorem atH1_sub (hT : 0 < T) (u v : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (u - v).atH1 hT t = u.atH1 hT t - v.atH1 hT t := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  unfold atH1; rw [sub_uW1, bochnerRep_sub]; rfl
@[simp] theorem atH1_smul (hT : 0 < T) (c : ℝ) (u : SpaceTimeH2H1 ha T)
    (t : Set.Icc (0 : ℝ) T) : (c • u).atH1 hT t = c • u.atH1 hT t := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  unfold atH1; rw [smul_uW1, bochnerRep_smul]; rfl

@[simp] theorem atL2_zero (hT : 0 < T) (t : Set.Icc (0 : ℝ) T) :
    (0 : SpaceTimeH2H1 ha T).atL2 hT t = 0 := by unfold atL2; simp
@[simp] theorem atL2_add (hT : 0 < T) (u v : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (u + v).atL2 hT t = u.atL2 hT t + v.atL2 hT t := by unfold atL2; simp
@[simp] theorem atL2_neg (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (-u).atL2 hT t = -u.atL2 hT t := by unfold atL2; simp [← H1InvWeight.toL2InvL_apply]
@[simp] theorem atL2_sub (hT : 0 < T) (u v : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (u - v).atL2 hT t = u.atL2 hT t - v.atL2 hT t := by unfold atL2; simp
@[simp] theorem atL2_smul (hT : 0 < T) (c : ℝ) (u : SpaceTimeH2H1 ha T)
    (t : Set.Icc (0 : ℝ) T) : (c • u).atL2 hT t = c • u.atL2 hT t := by unfold atL2; simp

@[simp] theorem atDeriv_zero (hT : 0 < T) (t : Set.Icc (0 : ℝ) T) :
    (0 : SpaceTimeH2H1 ha T).atDeriv hT t = 0 := by unfold atDeriv; simp
@[simp] theorem atDeriv_add (hT : 0 < T) (u v : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (u + v).atDeriv hT t = u.atDeriv hT t + v.atDeriv hT t := by unfold atDeriv; simp
@[simp] theorem atDeriv_neg (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (-u).atDeriv hT t = -u.atDeriv hT t := by unfold atDeriv; simp [← H1InvWeight.derivL_apply]
@[simp] theorem atDeriv_sub (hT : 0 < T) (u v : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (u - v).atDeriv hT t = u.atDeriv hT t - v.atDeriv hT t := by unfold atDeriv; simp
@[simp] theorem atDeriv_smul (hT : 0 < T) (c : ℝ) (u : SpaceTimeH2H1 ha T)
    (t : Set.Icc (0 : ℝ) T) : (c • u).atDeriv hT t = c • u.atDeriv hT t := by
  unfold atDeriv; simp

/-- Smooth scalar time-multiplication on $L^2(0,T; H^2_{1/a}) \cap H^1(0,T; H^1_{1/a})$. -/
def mulSmooth {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (u : SpaceTimeH2H1 ha T) :
    SpaceTimeH2H1 ha T :=
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  { uH2 := lpMulSmooth T hη u.uH2
    uW1 := bochnerW1pMulSmooth T hη u.uW1
    compat := by rw [lpMulSmooth_compLpL, u.compat, bochnerW1pValue_mulSmooth] }

@[simp] theorem mulSmooth_uH2 {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (u : SpaceTimeH2H1 ha T) : (u.mulSmooth hη).uH2 = lpMulSmooth T hη u.uH2 := by
  unfold mulSmooth; rfl

@[simp] theorem mulSmooth_uW1 {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (u : SpaceTimeH2H1 ha T) :
    (u.mulSmooth hη).uW1 =
      @bochnerW1pMulSmooth (H1InvWeight a) _ _ (H1InvWeight.completeSpace ha) T η hη u.uW1 := by
  unfold mulSmooth; rfl

theorem aSecondDerivLp_mulSmooth_ae {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (u : SpaceTimeH2H1 ha T) :
    ((u.mulSmooth hη).aSecondDerivLp : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ η t • (u.aSecondDerivLp : ℝ → L2InvWeight a) t := by
  unfold aSecondDerivLp mulSmooth; dsimp only; rw [lpMulSmooth_compLpL]
  exact lpMulSmooth_ae T hη _

theorem atH1_mulSmooth (hT : 0 < T) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (u.mulSmooth hη).atH1 hT t = η t.1 • u.atH1 hT t := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  unfold atH1 mulSmooth; dsimp only; exact bochnerRep_mulSmooth hT hη u.uW1 t

theorem atL2_mulSmooth (hT : 0 < T) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (u.mulSmooth hη).atL2 hT t = η t.1 • u.atL2 hT t := by
  unfold atL2
  rw [atH1_mulSmooth, ← H1InvWeight.toL2InvL_apply, map_smul, H1InvWeight.toL2InvL_apply]

theorem atDeriv_mulSmooth (hT : 0 < T) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    (u.mulSmooth hη).atDeriv hT t = η t.1 • u.atDeriv hT t := by
  unfold atDeriv
  rw [atH1_mulSmooth, ← H1InvWeight.derivL_apply, map_smul, H1InvWeight.derivL_apply]

/-- `ut` is the strong time derivative of `u` in `SpaceTimeH2H1 ha T`. -/
def HasTimeDeriv (u ut : SpaceTimeH2H1 ha T) : Prop :=
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  bochnerW1pValue ut.uW1 = bochnerW1pDeriv u.uW1

theorem hasTimeDeriv_iff (u ut : SpaceTimeH2H1 ha T) :
    u.HasTimeDeriv ut ↔
      @bochnerW1pValue T 2 _ (H1InvWeight a) _ _ (H1InvWeight.completeSpace ha) ut.uW1 =
        @bochnerW1pDeriv T 2 _ (H1InvWeight a) _ _ (H1InvWeight.completeSpace ha) u.uW1 := by
  unfold HasTimeDeriv; rfl

theorem hasTimeDeriv_toW1L2 {u ut : SpaceTimeH2H1 ha T} (h : u.HasTimeDeriv ut) :
    ut.valueL2 = u.timeDerivL2 := by
  let : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  rw [valueL2_def, timeDerivL2_def, toW1L2_def, toW1L2_def, bochnerW1pValue_mapL,
    bochnerW1pDeriv_mapL]
  unfold HasTimeDeriv at h
  exact congrArg _ h

end SpaceTimeH2H1

private theorem compMeasurePreserving_sub_left_involutive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ) (f : Lp E 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T)
      (MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) f) = f := by
  apply Lp.ext
  simp only [MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
  have hmp := (measurePreserving_sub_left_Ioo T).quasiMeasurePreserving
  have h1 := MeasureTheory.Lp.coeFn_compMeasurePreserving
    (MeasureTheory.Lp.compMeasurePreserving
      (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) f)
    (measurePreserving_sub_left_Ioo T)
  have h2 := hmp.ae (MeasureTheory.Lp.coeFn_compMeasurePreserving f
    (measurePreserving_sub_left_Ioo T))
  filter_upwards [h1, h2] with t ht1 ht2
  simp only [Function.comp_apply] at ht1 ht2 ⊢
  rw [ht1, ht2, sub_sub_cancel]

/-- Test and weak-time-derivative space $H^1(0,T; L^2_{1/a}(0,1)) \cap L^2(0,T; H^1_{1/a}(0,1))$. -/
structure TestSpaceH1 (a : ℝ → ℝ) (T : ℝ) where
  /-- Temporal $H^1(0,T; L^2_{1/a}(0,1))$ component. -/
  vW1 : BochnerW1p T 2 (L2InvWeight a)
  /-- Spatial $L^2(0,T; H^1_{1/a}(0,1))$ component. -/
  vH1 : Lp (H1InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))
  compat : bochnerW1pValue vW1 =
    H1InvWeight.toL2InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) vH1

namespace TestSpaceH1

variable {a : ℝ → ℝ} {T : ℝ}

@[ext]
theorem ext {u v : TestSpaceH1 a T} (h1 : u.vW1 = v.vW1) (h2 : u.vH1 = v.vH1) : u = v := by
  cases u; cases v; simp only [mk.injEq]; exact ⟨h1, h2⟩

instance : Zero (TestSpaceH1 a T) := ⟨⟨0, 0, by rw [bochnerW1pValue_zero, map_zero]⟩⟩
instance : Add (TestSpaceH1 a T) :=
  ⟨fun u v ↦ ⟨u.vW1 + v.vW1, u.vH1 + v.vH1, by
    rw [bochnerW1pValue_add, u.compat, v.compat, map_add]⟩⟩
instance : Neg (TestSpaceH1 a T) :=
  ⟨fun u ↦ ⟨-u.vW1, -u.vH1, by rw [bochnerW1pValue_neg, u.compat, map_neg]⟩⟩
instance : Sub (TestSpaceH1 a T) :=
  ⟨fun u v ↦ ⟨u.vW1 - v.vW1, u.vH1 - v.vH1, by
    rw [bochnerW1pValue_sub, u.compat, v.compat, map_sub]⟩⟩
instance : SMul ℝ (TestSpaceH1 a T) :=
  ⟨fun c u ↦ ⟨c • u.vW1, c • u.vH1, by rw [bochnerW1pValue_smul, u.compat, map_smul]⟩⟩
instance : SMul ℕ (TestSpaceH1 a T) :=
  ⟨fun n u ↦ ⟨n • u.vW1, n • u.vH1, by rw [bochnerW1pValue_nsmul, u.compat, map_nsmul]⟩⟩
instance : SMul ℤ (TestSpaceH1 a T) :=
  ⟨fun z u ↦ ⟨z • u.vW1, z • u.vH1, by rw [bochnerW1pValue_zsmul, u.compat, map_zsmul]⟩⟩

instance : AddCommGroup (TestSpaceH1 a T) :=
  Function.Injective.addCommGroup (fun v : TestSpaceH1 a T ↦ (v.vW1, v.vH1))
    (fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (TestSpaceH1 a T) :=
  Function.Injective.module ℝ
    ({ toFun := fun v ↦ (v.vW1, v.vH1), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      TestSpaceH1 a T →+
        BochnerW1p T 2 (L2InvWeight a) ×
          Lp (H1InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

@[simp] theorem zero_vW1 : (0 : TestSpaceH1 a T).vW1 = 0 := rfl
@[simp] theorem zero_vH1 : (0 : TestSpaceH1 a T).vH1 = 0 := rfl
@[simp] theorem add_vW1 (u v : TestSpaceH1 a T) : (u + v).vW1 = u.vW1 + v.vW1 := rfl
@[simp] theorem add_vH1 (u v : TestSpaceH1 a T) : (u + v).vH1 = u.vH1 + v.vH1 := rfl
@[simp] theorem neg_vW1 (u : TestSpaceH1 a T) : (-u).vW1 = -u.vW1 := rfl
@[simp] theorem neg_vH1 (u : TestSpaceH1 a T) : (-u).vH1 = -u.vH1 := rfl
@[simp] theorem sub_vW1 (u v : TestSpaceH1 a T) : (u - v).vW1 = u.vW1 - v.vW1 := rfl
@[simp] theorem sub_vH1 (u v : TestSpaceH1 a T) : (u - v).vH1 = u.vH1 - v.vH1 := rfl
@[simp] theorem smul_vW1 (c : ℝ) (u : TestSpaceH1 a T) : (c • u).vW1 = c • u.vW1 := rfl
@[simp] theorem smul_vH1 (c : ℝ) (u : TestSpaceH1 a T) : (c • u).vH1 = c • u.vH1 := rfl

/-- Continuous $L^2_{1/a}(0,1)$ trace $v(\cdot, t)$ for $t \in [0, T]$. -/
def atL2 (hT : 0 < T) (v : TestSpaceH1 a T) (t : Set.Icc (0 : ℝ) T) : L2InvWeight a :=
  bochnerRep hT v.vW1 t

theorem atL2_def (hT : 0 < T) (v : TestSpaceH1 a T) (t : Set.Icc (0 : ℝ) T) :
    v.atL2 hT t = bochnerRep hT v.vW1 t := by
  unfold atL2; rfl

/-- Weak time derivative $v_t \in L^2(0,T; L^2_{1/a}(0,1))$. -/
def timeDerivL2 (v : TestSpaceH1 a T) :
    Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  bochnerW1pDeriv v.vW1

theorem timeDerivL2_def (v : TestSpaceH1 a T) : v.timeDerivL2 = bochnerW1pDeriv v.vW1 := by
  unfold timeDerivL2; rfl

/-- Spatial derivative $v_x \in L^2(0,T; L^2(0,1))$. -/
def derivLp (v : TestSpaceH1 a T) :
    Lp (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  H1InvWeight.derivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) v.vH1

theorem derivLp_def (v : TestSpaceH1 a T) :
    v.derivLp = H1InvWeight.derivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) v.vH1 := by
  unfold derivLp; rfl

@[simp] theorem atL2_zero (hT : 0 < T) (t : Set.Icc (0 : ℝ) T) :
    (0 : TestSpaceH1 a T).atL2 hT t = 0 := by unfold atL2; simp
@[simp] theorem atL2_add (hT : 0 < T) (u v : TestSpaceH1 a T) (t : Set.Icc (0 : ℝ) T) :
    (u + v).atL2 hT t = u.atL2 hT t + v.atL2 hT t := by unfold atL2; simp
@[simp] theorem atL2_neg (hT : 0 < T) (v : TestSpaceH1 a T) (t : Set.Icc (0 : ℝ) T) :
    (-v).atL2 hT t = -v.atL2 hT t := by unfold atL2; simp
@[simp] theorem atL2_sub (hT : 0 < T) (u v : TestSpaceH1 a T) (t : Set.Icc (0 : ℝ) T) :
    (u - v).atL2 hT t = u.atL2 hT t - v.atL2 hT t := by unfold atL2; simp
@[simp] theorem atL2_smul (hT : 0 < T) (c : ℝ) (v : TestSpaceH1 a T) (t : Set.Icc (0 : ℝ) T) :
    (c • v).atL2 hT t = c • v.atL2 hT t := by unfold atL2; simp

@[simp] theorem timeDerivL2_zero : (0 : TestSpaceH1 a T).timeDerivL2 = 0 := by
  unfold timeDerivL2; simp
@[simp] theorem timeDerivL2_add (u v : TestSpaceH1 a T) :
    (u + v).timeDerivL2 = u.timeDerivL2 + v.timeDerivL2 := by unfold timeDerivL2; simp
@[simp] theorem timeDerivL2_neg (v : TestSpaceH1 a T) : (-v).timeDerivL2 = -v.timeDerivL2 := by
  unfold timeDerivL2; simp
@[simp] theorem timeDerivL2_sub (u v : TestSpaceH1 a T) :
    (u - v).timeDerivL2 = u.timeDerivL2 - v.timeDerivL2 := by unfold timeDerivL2; simp
@[simp] theorem timeDerivL2_smul (c : ℝ) (v : TestSpaceH1 a T) :
    (c • v).timeDerivL2 = c • v.timeDerivL2 := by unfold timeDerivL2; simp

@[simp] theorem derivLp_zero : (0 : TestSpaceH1 a T).derivLp = 0 := by
  unfold derivLp; rw [zero_vH1, map_zero]
@[simp] theorem derivLp_add (u v : TestSpaceH1 a T) : (u + v).derivLp = u.derivLp + v.derivLp := by
  unfold derivLp; rw [add_vH1, map_add]
@[simp] theorem derivLp_neg (v : TestSpaceH1 a T) : (-v).derivLp = -v.derivLp := by
  unfold derivLp; rw [neg_vH1, map_neg]
@[simp] theorem derivLp_sub (u v : TestSpaceH1 a T) : (u - v).derivLp = u.derivLp - v.derivLp := by
  unfold derivLp; rw [sub_vH1, map_sub]
@[simp] theorem derivLp_smul (c : ℝ) (v : TestSpaceH1 a T) :
    (c • v).derivLp = c • v.derivLp := by
  unfold derivLp; rw [smul_vH1, map_smul]

/-- Time-reversal $t \mapsto v(T - t)$ on `TestSpaceH1 a T`. -/
def timeRev (hT : 0 < T) (v : TestSpaceH1 a T) : TestSpaceH1 a T where
  vW1 := bochnerW1pTimeRev hT v.vW1
  vH1 := MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := H1InvWeight a) (p := 2) (𝕜 := ℝ)
    (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) v.vH1
  compat := by
    rw [bochnerW1pValue_timeRev, v.compat]
    apply Lp.ext
    simp only [MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
    filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving
        (H1InvWeight.toL2InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) v.vH1)
        (measurePreserving_sub_left_Ioo T),
      H1InvWeight.toL2InvL.coeFn_compLpL
        (MeasureTheory.Lp.compMeasurePreserving
          (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) v.vH1),
      MeasureTheory.Lp.coeFn_compMeasurePreserving v.vH1 (measurePreserving_sub_left_Ioo T),
      (measurePreserving_sub_left_Ioo T).quasiMeasurePreserving.ae
        (H1InvWeight.toL2InvL.coeFn_compLpL v.vH1)] with t h1 h2 h3 h4
    rw [h1, h2, h3]; dsimp only [Function.comp_apply]; rw [h4]

@[simp] theorem timeRev_vW1 (hT : 0 < T) (v : TestSpaceH1 a T) :
    (v.timeRev hT).vW1 = bochnerW1pTimeRev hT v.vW1 := by
  unfold timeRev; rfl

@[simp] theorem timeRev_vH1 (hT : 0 < T) (v : TestSpaceH1 a T) :
    (v.timeRev hT).vH1 =
      MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := H1InvWeight a) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) v.vH1 := by
  unfold timeRev; rfl

@[simp] theorem timeRev_timeRev (hT : 0 < T) (v : TestSpaceH1 a T) :
    (v.timeRev hT).timeRev hT = v := by
  apply ext
  · simp
  · simp only [timeRev_vH1, compMeasurePreserving_sub_left_involutive]

@[simp] theorem timeRev_add (hT : 0 < T) (u v : TestSpaceH1 a T) :
    (u + v).timeRev hT = u.timeRev hT + v.timeRev hT := by
  apply ext <;> simp

@[simp] theorem timeRev_sub (hT : 0 < T) (u v : TestSpaceH1 a T) :
    (u - v).timeRev hT = u.timeRev hT - v.timeRev hT := by
  apply ext <;> simp

@[simp] theorem timeRev_smul (hT : 0 < T) (c : ℝ) (v : TestSpaceH1 a T) :
    (c • v).timeRev hT = c • v.timeRev hT := by
  apply ext <;> simp

@[simp] theorem atL2_timeRev (hT : 0 < T) (v : TestSpaceH1 a T) (t : Set.Icc (0 : ℝ) T) :
    (v.timeRev hT).atL2 hT t =
      v.atL2 hT ⟨T - t.1, sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩ := by
  unfold atL2; simp

theorem timeDerivL2_timeRev (hT : 0 < T) (v : TestSpaceH1 a T) :
    (v.timeRev hT).timeDerivL2 =
      -(MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := L2InvWeight a) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) v.timeDerivL2) := by
  unfold timeDerivL2; simp

theorem derivLp_timeRev (hT : 0 < T) (v : TestSpaceH1 a T) :
    (v.timeRev hT).derivLp =
      MeasureTheory.Lp.compMeasurePreservingₗᵢ
        (E := Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) v.derivLp := by
  unfold derivLp
  apply Lp.ext
  simp only [timeRev_vH1, MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
  filter_upwards [H1InvWeight.derivL.coeFn_compLpL
      (MeasureTheory.Lp.compMeasurePreserving
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) v.vH1),
    MeasureTheory.Lp.coeFn_compMeasurePreserving v.vH1 (measurePreserving_sub_left_Ioo T),
    MeasureTheory.Lp.coeFn_compMeasurePreserving
      (H1InvWeight.derivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) v.vH1)
      (measurePreserving_sub_left_Ioo T),
    (measurePreserving_sub_left_Ioo T).quasiMeasurePreserving.ae
      (H1InvWeight.derivL.coeFn_compLpL v.vH1)] with t h1 h2 h3 h4
  rw [h1, h2, h3]; dsimp only [Function.comp_apply]; rw [h4]

end TestSpaceH1

/-- Embed `SpaceTimeH2H1 ha T` into `TestSpaceH1 a T`. -/
def SpaceTimeH2H1.toTestSpaceH1 {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    (u : SpaceTimeH2H1 ha T) : TestSpaceH1 a T where
  vW1 := u.toW1L2
  vH1 := H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH2
  compat := by
    have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
    rw [u.compat]; unfold SpaceTimeH2H1.toW1L2; rw [bochnerW1pValue_mapL]

@[simp] theorem SpaceTimeH2H1.toTestSpaceH1_vW1 {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    {T : ℝ} (u : SpaceTimeH2H1 ha T) : u.toTestSpaceH1.vW1 = u.toW1L2 := by
  unfold toTestSpaceH1; rfl

@[simp] theorem SpaceTimeH2H1.toTestSpaceH1_vH1 {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    {T : ℝ} (u : SpaceTimeH2H1 ha T) :
    u.toTestSpaceH1.vH1 =
      H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH2 := by
  unfold toTestSpaceH1; rfl

theorem SpaceTimeH2H1.toTestSpaceH1_atL2 {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    (hT : 0 < T) (u : SpaceTimeH2H1 ha T) (t : Set.Icc (0 : ℝ) T) :
    u.toTestSpaceH1.atL2 hT t = u.atL2 hT t := by
  rw [TestSpaceH1.atL2_def, toTestSpaceH1_vW1, atL2_eq_bochnerRep]

theorem SpaceTimeH2H1.toTestSpaceH1_timeDerivL2 {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    (u : SpaceTimeH2H1 ha T) : u.toTestSpaceH1.timeDerivL2 = u.timeDerivL2 := by
  rw [TestSpaceH1.timeDerivL2_def, toTestSpaceH1_vW1, timeDerivL2_def]

/-- Weak solution space $C([0,T]; L^2_{1/a}(0,1)) \cap L^2(0,T; H^1_{1/a}(0,1))$. -/
structure WeakSpaceTimeH1 (a : ℝ → ℝ) (T : ℝ) where
  /-- Continuous trajectory in $C([0,T]; L^2_{1/a}(0,1))$. -/
  uCont : C(Set.Icc (0 : ℝ) T, L2InvWeight a)
  /-- Spatial $L^2(0,T; H^1_{1/a}(0,1))$ component. -/
  uH1 : Lp (H1InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))
  compat : ∀ hT : 0 < T,
    (H1InvWeight.toL2InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) uH1 :
      ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
        fun t ↦ uCont (projIcc 0 T hT.le t)

namespace WeakSpaceTimeH1

variable {a : ℝ → ℝ} {T : ℝ}

@[ext]
theorem ext {u v : WeakSpaceTimeH1 a T} (h1 : u.uCont = v.uCont) (h2 : u.uH1 = v.uH1) :
    u = v := by
  cases u; cases v; simp only [mk.injEq]; exact ⟨h1, h2⟩

private abbrev h1ToL2Lp (a : ℝ → ℝ) (T : ℝ) :=
  (H1InvWeight.toL2InvL (a := a)).compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T))

instance : Zero (WeakSpaceTimeH1 a T) := ⟨⟨0, 0, fun _ ↦ by
  simp only [map_zero]
  exact (Lp.coeFn_zero (L2InvWeight a) 2 _).trans (EventuallyEq.of_eq rfl)⟩⟩
instance : Add (WeakSpaceTimeH1 a T) :=
  ⟨fun u v ↦ ⟨u.uCont + v.uCont, u.uH1 + v.uH1, fun hT ↦ by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (h1ToL2Lp a T u.uH1) (h1ToL2Lp a T v.uH1),
      u.compat hT, v.compat hT] with t hadd hu hv
    rw [hadd, Pi.add_apply, hu, hv, ContinuousMap.add_apply]⟩⟩
instance : Neg (WeakSpaceTimeH1 a T) :=
  ⟨fun u ↦ ⟨-u.uCont, -u.uH1, fun hT ↦ by
    rw [map_neg]
    filter_upwards [Lp.coeFn_neg (h1ToL2Lp a T u.uH1), u.compat hT] with t hneg hu
    rw [hneg, Pi.neg_apply, hu, ContinuousMap.neg_apply]⟩⟩
instance : Sub (WeakSpaceTimeH1 a T) :=
  ⟨fun u v ↦ ⟨u.uCont - v.uCont, u.uH1 - v.uH1, fun hT ↦ by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (h1ToL2Lp a T u.uH1) (h1ToL2Lp a T v.uH1),
      u.compat hT, v.compat hT] with t hsub hu hv
    rw [hsub, Pi.sub_apply, hu, hv, ContinuousMap.sub_apply]⟩⟩
instance : SMul ℝ (WeakSpaceTimeH1 a T) :=
  ⟨fun c u ↦ ⟨c • u.uCont, c • u.uH1, fun hT ↦ by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (h1ToL2Lp a T u.uH1), u.compat hT] with t hsmul hu
    rw [hsmul, Pi.smul_apply, hu, ContinuousMap.smul_apply]⟩⟩
instance : SMul ℕ (WeakSpaceTimeH1 a T) :=
  ⟨fun n u ↦ ⟨n • u.uCont, n • u.uH1, fun hT ↦ by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    filter_upwards [Lp.coeFn_smul (n : ℝ) (h1ToL2Lp a T u.uH1), u.compat hT] with t hsmul hu
    rw [hsmul, Pi.smul_apply, hu, ContinuousMap.smul_apply, Nat.cast_smul_eq_nsmul]⟩⟩
instance : SMul ℤ (WeakSpaceTimeH1 a T) :=
  ⟨fun z u ↦ ⟨z • u.uCont, z • u.uH1, fun hT ↦ by
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    filter_upwards [Lp.coeFn_smul (z : ℝ) (h1ToL2Lp a T u.uH1), u.compat hT] with t hsmul hu
    rw [hsmul, Pi.smul_apply, hu, ContinuousMap.smul_apply, Int.cast_smul_eq_zsmul]⟩⟩

instance : AddCommGroup (WeakSpaceTimeH1 a T) :=
  Function.Injective.addCommGroup (fun u : WeakSpaceTimeH1 a T ↦ (u.uCont, u.uH1))
    (fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (WeakSpaceTimeH1 a T) :=
  Function.Injective.module ℝ
    ({ toFun := fun u ↦ (u.uCont, u.uH1), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      WeakSpaceTimeH1 a T →+
        C(Set.Icc (0 : ℝ) T, L2InvWeight a) ×
          Lp (H1InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

@[simp] theorem zero_uCont : (0 : WeakSpaceTimeH1 a T).uCont = 0 := rfl
@[simp] theorem zero_uH1 : (0 : WeakSpaceTimeH1 a T).uH1 = 0 := rfl
@[simp] theorem add_uCont (u v : WeakSpaceTimeH1 a T) : (u + v).uCont = u.uCont + v.uCont := rfl
@[simp] theorem add_uH1 (u v : WeakSpaceTimeH1 a T) : (u + v).uH1 = u.uH1 + v.uH1 := rfl
@[simp] theorem neg_uCont (u : WeakSpaceTimeH1 a T) : (-u).uCont = -u.uCont := rfl
@[simp] theorem neg_uH1 (u : WeakSpaceTimeH1 a T) : (-u).uH1 = -u.uH1 := rfl
@[simp] theorem sub_uCont (u v : WeakSpaceTimeH1 a T) : (u - v).uCont = u.uCont - v.uCont := rfl
@[simp] theorem sub_uH1 (u v : WeakSpaceTimeH1 a T) : (u - v).uH1 = u.uH1 - v.uH1 := rfl
@[simp] theorem smul_uCont (c : ℝ) (u : WeakSpaceTimeH1 a T) : (c • u).uCont = c • u.uCont := rfl
@[simp] theorem smul_uH1 (c : ℝ) (u : WeakSpaceTimeH1 a T) : (c • u).uH1 = c • u.uH1 := rfl

/-- Value field in $L^2(0,T; L^2_{1/a}(0,1))$. -/
def valueL2 (u : WeakSpaceTimeH1 a T) :
    Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  H1InvWeight.toL2InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH1

theorem valueL2_def (u : WeakSpaceTimeH1 a T) :
    u.valueL2 = H1InvWeight.toL2InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH1 := by
  unfold valueL2; rfl

/-- Spatial derivative $u_x \in L^2(0,T; L^2(0,1))$. -/
def derivLp (u : WeakSpaceTimeH1 a T) :
    Lp (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  H1InvWeight.derivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH1

theorem derivLp_def (u : WeakSpaceTimeH1 a T) :
    u.derivLp = H1InvWeight.derivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH1 := by
  unfold derivLp; rfl

@[simp] theorem valueL2_zero : (0 : WeakSpaceTimeH1 a T).valueL2 = 0 := by
  unfold valueL2; rw [zero_uH1, map_zero]
@[simp] theorem valueL2_add (u v : WeakSpaceTimeH1 a T) :
    (u + v).valueL2 = u.valueL2 + v.valueL2 := by unfold valueL2; rw [add_uH1, map_add]
@[simp] theorem valueL2_neg (u : WeakSpaceTimeH1 a T) : (-u).valueL2 = -u.valueL2 := by
  unfold valueL2; rw [neg_uH1, map_neg]
@[simp] theorem valueL2_sub (u v : WeakSpaceTimeH1 a T) :
    (u - v).valueL2 = u.valueL2 - v.valueL2 := by unfold valueL2; rw [sub_uH1, map_sub]
@[simp] theorem valueL2_smul (c : ℝ) (u : WeakSpaceTimeH1 a T) :
    (c • u).valueL2 = c • u.valueL2 := by unfold valueL2; rw [smul_uH1, map_smul]

@[simp] theorem derivLp_zero : (0 : WeakSpaceTimeH1 a T).derivLp = 0 := by
  unfold derivLp; rw [zero_uH1, map_zero]
@[simp] theorem derivLp_add (u v : WeakSpaceTimeH1 a T) :
    (u + v).derivLp = u.derivLp + v.derivLp := by unfold derivLp; rw [add_uH1, map_add]
@[simp] theorem derivLp_neg (u : WeakSpaceTimeH1 a T) : (-u).derivLp = -u.derivLp := by
  unfold derivLp; rw [neg_uH1, map_neg]
@[simp] theorem derivLp_sub (u v : WeakSpaceTimeH1 a T) :
    (u - v).derivLp = u.derivLp - v.derivLp := by unfold derivLp; rw [sub_uH1, map_sub]
@[simp] theorem derivLp_smul (c : ℝ) (u : WeakSpaceTimeH1 a T) :
    (c • u).derivLp = c • u.derivLp := by unfold derivLp; rw [smul_uH1, map_smul]

/-- Time-reversal $t \mapsto u(T - t)$ on `WeakSpaceTimeH1 a T`. -/
def timeRev (hT : 0 < T) (u : WeakSpaceTimeH1 a T) : WeakSpaceTimeH1 a T where
  uCont := ⟨fun t ↦ u.uCont ⟨T - t.1, sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩,
    u.uCont.continuous.comp
      (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _)⟩
  uH1 := MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := H1InvWeight a) (p := 2) (𝕜 := ℝ)
    (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) u.uH1
  compat hT' := by
    have hmp := (measurePreserving_sub_left_Ioo T).quasiMeasurePreserving
    simp only [MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
    filter_upwards [H1InvWeight.toL2InvL.coeFn_compLpL
        (MeasureTheory.Lp.compMeasurePreserving
          (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) u.uH1),
      MeasureTheory.Lp.coeFn_compMeasurePreserving u.uH1 (measurePreserving_sub_left_Ioo T),
      hmp.ae (u.compat hT),
      hmp.ae (H1InvWeight.toL2InvL.coeFn_compLpL u.uH1),
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4 hmem
    have hTs : T - t ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    have ht_cc : t ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hmem
    rw [h1, h2]
    dsimp only [Function.comp_apply]
    rw [← h4, h3]
    change u.uCont (projIcc 0 T hT.le (T - t)) =
      u.uCont ⟨T - (projIcc 0 T hT'.le t).1, _⟩
    rw [projIcc_of_mem hT.le hTs, projIcc_of_mem hT'.le ht_cc]

@[simp] theorem timeRev_uCont_apply (hT : 0 < T) (u : WeakSpaceTimeH1 a T)
    (t : Set.Icc (0 : ℝ) T) :
    (u.timeRev hT).uCont t =
      u.uCont ⟨T - t.1, sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩ := by
  unfold timeRev; rfl

@[simp] theorem timeRev_uH1 (hT : 0 < T) (u : WeakSpaceTimeH1 a T) :
    (u.timeRev hT).uH1 =
      MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := H1InvWeight a) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) u.uH1 := by
  unfold timeRev; rfl

@[simp] theorem timeRev_timeRev (hT : 0 < T) (u : WeakSpaceTimeH1 a T) :
    (u.timeRev hT).timeRev hT = u := by
  apply ext
  · ext1 t; simp only [timeRev_uCont_apply, sub_sub_cancel]
  · simp only [timeRev_uH1, compMeasurePreserving_sub_left_involutive]

@[simp] theorem timeRev_add (hT : 0 < T) (u v : WeakSpaceTimeH1 a T) :
    (u + v).timeRev hT = u.timeRev hT + v.timeRev hT := by
  apply ext
  · ext1 t; simp
  · simp

@[simp] theorem timeRev_sub (hT : 0 < T) (u v : WeakSpaceTimeH1 a T) :
    (u - v).timeRev hT = u.timeRev hT - v.timeRev hT := by
  apply ext
  · ext1 t; simp
  · simp

@[simp] theorem timeRev_smul (hT : 0 < T) (c : ℝ) (u : WeakSpaceTimeH1 a T) :
    (c • u).timeRev hT = c • u.timeRev hT := by
  apply ext
  · ext1 t; simp
  · simp

theorem valueL2_timeRev (hT : 0 < T) (u : WeakSpaceTimeH1 a T) :
    (u.timeRev hT).valueL2 =
      MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := L2InvWeight a) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) u.valueL2 := by
  unfold valueL2
  apply Lp.ext
  simp only [timeRev_uH1, MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
  filter_upwards [H1InvWeight.toL2InvL.coeFn_compLpL
      (MeasureTheory.Lp.compMeasurePreserving
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) u.uH1),
    MeasureTheory.Lp.coeFn_compMeasurePreserving u.uH1 (measurePreserving_sub_left_Ioo T),
    MeasureTheory.Lp.coeFn_compMeasurePreserving
      (H1InvWeight.toL2InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH1)
      (measurePreserving_sub_left_Ioo T),
    (measurePreserving_sub_left_Ioo T).quasiMeasurePreserving.ae
      (H1InvWeight.toL2InvL.coeFn_compLpL u.uH1)] with t h1 h2 h3 h4
  rw [h1, h2, h3]; dsimp only [Function.comp_apply]; rw [h4]

theorem derivLp_timeRev (hT : 0 < T) (u : WeakSpaceTimeH1 a T) :
    (u.timeRev hT).derivLp =
      MeasureTheory.Lp.compMeasurePreservingₗᵢ
        (E := Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) u.derivLp := by
  unfold derivLp
  apply Lp.ext
  simp only [timeRev_uH1, MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
  filter_upwards [H1InvWeight.derivL.coeFn_compLpL
      (MeasureTheory.Lp.compMeasurePreserving
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) u.uH1),
    MeasureTheory.Lp.coeFn_compMeasurePreserving u.uH1 (measurePreserving_sub_left_Ioo T),
    MeasureTheory.Lp.coeFn_compMeasurePreserving
      (H1InvWeight.derivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) u.uH1)
      (measurePreserving_sub_left_Ioo T),
    (measurePreserving_sub_left_Ioo T).quasiMeasurePreserving.ae
      (H1InvWeight.derivL.coeFn_compLpL u.uH1)] with t h1 h2 h3 h4
  rw [h1, h2, h3]; dsimp only [Function.comp_apply]; rw [h4]

end WeakSpaceTimeH1

/-- Embed `TestSpaceH1 a T` into `WeakSpaceTimeH1 a T`. -/
def TestSpaceH1.toWeakSpaceTimeH1 {a : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (v : TestSpaceH1 a T) :
    WeakSpaceTimeH1 a T where
  uCont := bochnerRep hT v.vW1
  uH1 := v.vH1
  compat _ := by
    rw [← v.compat]
    exact bochnerRep_ae_eq hT v.vW1

@[simp] theorem TestSpaceH1.toWeakSpaceTimeH1_uCont {a : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (v : TestSpaceH1 a T) : (v.toWeakSpaceTimeH1 hT).uCont = bochnerRep hT v.vW1 := by
  unfold toWeakSpaceTimeH1; rfl

@[simp] theorem TestSpaceH1.toWeakSpaceTimeH1_uH1 {a : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (v : TestSpaceH1 a T) : (v.toWeakSpaceTimeH1 hT).uH1 = v.vH1 := by
  unfold toWeakSpaceTimeH1; rfl

theorem TestSpaceH1.toWeakSpaceTimeH1_valueL2 {a : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (v : TestSpaceH1 a T) : (v.toWeakSpaceTimeH1 hT).valueL2 = bochnerW1pValue v.vW1 := by
  rw [WeakSpaceTimeH1.valueL2_def, toWeakSpaceTimeH1_uH1, ← v.compat]

theorem TestSpaceH1.toWeakSpaceTimeH1_derivLp {a : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (v : TestSpaceH1 a T) : (v.toWeakSpaceTimeH1 hT).derivLp = v.derivLp := by
  rw [WeakSpaceTimeH1.derivLp_def, toWeakSpaceTimeH1_uH1, derivLp_def]

/-! ### PDE solution predicates -/

/-- Strong solution of the linear degenerate parabolic equation `\eqref{eq1to1}`:
$u_t - a u_{xx} = G$ in $L^2(0,T; L^2_{1/a}(0,1))$. -/
def IsLinearBackwardSol {a : ℝ → ℝ} {ha : IsDegenerateWeight a} (T : ℝ)
    (u : SpaceTimeH2H1 ha T) (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    Prop :=
  u.timeDerivL2 - u.aSecondDerivLp = G

theorem isLinearBackwardSol_iff {a : ℝ → ℝ} {ha : IsDegenerateWeight a} (T : ℝ)
    (u : SpaceTimeH2H1 ha T) (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    IsLinearBackwardSol T u G ↔ u.timeDerivL2 - u.aSecondDerivLp = G :=
  Iff.rfl

/-- Weak solution of the inhomogeneous linear problem `\eqref{eq1to1}` (Theorem `thmgenni`). -/
def IsWeakLinearForcingSol (a : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (u : WeakSpaceTimeH1 a T)
    (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (u₀ : L2InvWeight a) : Prop :=
  u.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀ ∧
    ∀ v : TestSpaceH1 a T,
      ⟪u.uCont ⟨T, right_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩⟫_ℝ -
          ⟪u.uCont ⟨0, left_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩⟫_ℝ -
          ∫ t in Set.Ioo (0 : ℝ) T, ⟪u.valueL2 t, v.timeDerivL2 t⟫_ℝ =
        -(∫ t in Set.Ioo (0 : ℝ) T, ⟪u.derivLp t, v.derivLp t⟫_ℝ) +
          ∫ t in Set.Ioo (0 : ℝ) T,
            ⟪G t, (H1InvWeight.toL2InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) v.vH1) t⟫_ℝ

theorem isWeakLinearForcingSol_iff (a : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (u : WeakSpaceTimeH1 a T)
    (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) (u₀ : L2InvWeight a) :
    IsWeakLinearForcingSol a hT u G u₀ ↔
      u.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀ ∧
        ∀ v : TestSpaceH1 a T,
          ⟪u.uCont ⟨T, right_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩⟫_ℝ -
              ⟪u.uCont ⟨0, left_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩⟫_ℝ -
              ∫ t in Set.Ioo (0 : ℝ) T, ⟪u.valueL2 t, v.timeDerivL2 t⟫_ℝ =
            -(∫ t in Set.Ioo (0 : ℝ) T, ⟪u.derivLp t, v.derivLp t⟫_ℝ) +
              ∫ t in Set.Ioo (0 : ℝ) T,
                ⟪G t, (H1InvWeight.toL2InvL.compLpL 2
                  (volume.restrict (Set.Ioo (0 : ℝ) T)) v.vH1) t⟫_ℝ :=
  Iff.rfl

/-- Weak solution of the homogeneous linear problem `\eqref{eq1to10}`
(Definition `Identication_HJ.tex:674`). -/
def IsWeakLinearSol (a : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (u : WeakSpaceTimeH1 a T)
    (f : L2InvWeight a) : Prop :=
  u.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ = f ∧
    ∀ v : TestSpaceH1 a T,
      ⟪u.uCont ⟨T, right_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩⟫_ℝ -
          ⟪u.uCont ⟨0, left_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩⟫_ℝ -
          ∫ t in Set.Ioo (0 : ℝ) T, ⟪u.valueL2 t, v.timeDerivL2 t⟫_ℝ =
        -∫ t in Set.Ioo (0 : ℝ) T, ⟪u.derivLp t, v.derivLp t⟫_ℝ

theorem isWeakLinearSol_iff (a : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (u : WeakSpaceTimeH1 a T)
    (f : L2InvWeight a) :
    IsWeakLinearSol a hT u f ↔
      u.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ = f ∧
        ∀ v : TestSpaceH1 a T,
          ⟪u.uCont ⟨T, right_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩⟫_ℝ -
              ⟪u.uCont ⟨0, left_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩⟫_ℝ -
              ∫ t in Set.Ioo (0 : ℝ) T, ⟪u.valueL2 t, v.timeDerivL2 t⟫_ℝ =
            -∫ t in Set.Ioo (0 : ℝ) T, ⟪u.derivLp t, v.derivLp t⟫_ℝ :=
  Iff.rfl

theorem isWeakLinearSol_iff_forcing_zero (a : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (u : WeakSpaceTimeH1 a T) (f : L2InvWeight a) :
    IsWeakLinearSol a hT u f ↔ IsWeakLinearForcingSol a hT u 0 f := by
  refine and_congr Iff.rfl (forall_congr' fun v ↦ ?_)
  have hz : ∫ t in Set.Ioo (0 : ℝ) T,
      ⟪(0 : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) t,
        (H1InvWeight.toL2InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) v.vH1) t⟫_ℝ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))]
      with t ht
    simp only [ht, Pi.zero_apply, inner_zero_left]
  rw [hz, add_zero]

/-- Weak solution of the adjoint problem `\eqref{eq1to5}` / `\eqref{eq1to7}`:
$\psi_t + a \psi_{xx} = 0$ on $(0,1) \times (0,T)$, $\psi(\cdot, T) = \psi_T$. -/
def IsWeakAdjointSol (a : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (ψ : WeakSpaceTimeH1 a T)
    (ψT : L2InvWeight a) : Prop :=
  ψ.uCont ⟨T, right_mem_Icc.mpr hT.le⟩ = ψT ∧
    ∀ v : TestSpaceH1 a T,
      -(⟪ψ.uCont ⟨T, right_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩⟫_ℝ -
          ⟪ψ.uCont ⟨0, left_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩⟫_ℝ -
          ∫ t in Set.Ioo (0 : ℝ) T, ⟪ψ.valueL2 t, v.timeDerivL2 t⟫_ℝ) =
        -∫ t in Set.Ioo (0 : ℝ) T, ⟪ψ.derivLp t, v.derivLp t⟫_ℝ

theorem isWeakAdjointSol_iff (a : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (ψ : WeakSpaceTimeH1 a T)
    (ψT : L2InvWeight a) :
    IsWeakAdjointSol a hT ψ ψT ↔
      ψ.uCont ⟨T, right_mem_Icc.mpr hT.le⟩ = ψT ∧
        ∀ v : TestSpaceH1 a T,
          -(⟪ψ.uCont ⟨T, right_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩⟫_ℝ -
              ⟪ψ.uCont ⟨0, left_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩⟫_ℝ -
              ∫ t in Set.Ioo (0 : ℝ) T, ⟪ψ.valueL2 t, v.timeDerivL2 t⟫_ℝ) =
            -∫ t in Set.Ioo (0 : ℝ) T, ⟪ψ.derivLp t, v.derivLp t⟫_ℝ :=
  Iff.rfl

private theorem integral_timeRev_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) (f g : Lp E 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    ∫ t in Set.Ioo (0 : ℝ) T,
        ⟪(MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) (𝕜 := ℝ)
            (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) f) t, g t⟫_ℝ =
      ∫ t in Set.Ioo (0 : ℝ) T,
        ⟪f t,
          (MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) (𝕜 := ℝ)
            (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) g) t⟫_ℝ := by
  have hmp := measurePreserving_sub_left_Ioo T
  have hf := MeasureTheory.Lp.coeFn_compMeasurePreserving f hmp
  have hg := MeasureTheory.Lp.coeFn_compMeasurePreserving g hmp
  have hL : ∫ t in Set.Ioo (0 : ℝ) T,
      ⟪(MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) (𝕜 := ℝ)
          (fun t ↦ T - t) hmp f) t, g t⟫_ℝ =
      ∫ t in Set.Ioo (0 : ℝ) T, ⟪f (T - t), g t⟫_ℝ := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hf] with t ht hmem
    simp only [MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
    rw [ht hmem]; rfl
  have hR : ∫ t in Set.Ioo (0 : ℝ) T,
      ⟪f t,
        (MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) (𝕜 := ℝ)
          (fun t ↦ T - t) hmp g) t⟫_ℝ =
      ∫ t in Set.Ioo (0 : ℝ) T, ⟪f t, g (T - t)⟫_ℝ := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hg] with t ht hmem
    simp only [MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
    rw [ht hmem]; rfl
  rw [hL, hR]
  by_cases hT : 0 ≤ T
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
    simpa only [sub_zero, sub_self, sub_sub_cancel] using
      intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := T)
        (fun s ↦ ⟪(f : ℝ → E) s, (g : ℝ → E) (T - s)⟫_ℝ) T
  · have hnull : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T), False := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ by linarith [ht.1, ht.2]
    rw [MeasureTheory.integral_eq_zero_of_ae (hnull.mono fun _ h ↦ False.elim h),
      MeasureTheory.integral_eq_zero_of_ae (hnull.mono fun _ h ↦ False.elim h)]

private theorem integral_inner_neg_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : ℝ) (f g : Lp E 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    ∫ t in Set.Ioo (0 : ℝ) T, ⟪f t, (-g) t⟫_ℝ = -∫ t in Set.Ioo (0 : ℝ) T, ⟪f t, g t⟫_ℝ := by
  rw [← MeasureTheory.integral_neg]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_neg g)] with t ht hmem
  rw [ht hmem, Pi.neg_apply, inner_neg_right]

theorem isWeakAdjointSol_iff_timeRev (a : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (ψ : WeakSpaceTimeH1 a T) (ψT : L2InvWeight a) :
    IsWeakAdjointSol a hT ψ ψT ↔ IsWeakLinearSol a hT (ψ.timeRev hT) ψT := by
  have hev : (ψ.timeRev hT).uCont ⟨0, left_mem_Icc.mpr hT.le⟩ =
      ψ.uCont ⟨T, right_mem_Icc.mpr hT.le⟩ := by
    simp only [WeakSpaceTimeH1.timeRev_uCont_apply, sub_zero]
  refine and_congr (by rw [hev]) ?_
  constructor <;> intro h w
  · have hw := h (w.timeRev hT)
    have h0 : (w.timeRev hT).atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩ =
        w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩ := by
      simp only [TestSpaceH1.atL2_timeRev, sub_zero]
    have hT' : (w.timeRev hT).atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩ =
        w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩ := by
      simp only [TestSpaceH1.atL2_timeRev, sub_self]
    have hΨT : (ψ.timeRev hT).uCont ⟨T, right_mem_Icc.mpr hT.le⟩ =
        ψ.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ := by
      simp only [WeakSpaceTimeH1.timeRev_uCont_apply, sub_self]
    have htd : ∫ t in Set.Ioo (0 : ℝ) T, ⟪ψ.valueL2 t, (w.timeRev hT).timeDerivL2 t⟫_ℝ =
        -∫ t in Set.Ioo (0 : ℝ) T, ⟪(ψ.timeRev hT).valueL2 t, w.timeDerivL2 t⟫_ℝ := by
      rw [TestSpaceH1.timeDerivL2_timeRev, WeakSpaceTimeH1.valueL2_timeRev,
        integral_inner_neg_right, ← integral_timeRev_inner T ψ.valueL2 w.timeDerivL2]
    have hdx : ∫ t in Set.Ioo (0 : ℝ) T, ⟪ψ.derivLp t, (w.timeRev hT).derivLp t⟫_ℝ =
        ∫ t in Set.Ioo (0 : ℝ) T, ⟪(ψ.timeRev hT).derivLp t, w.derivLp t⟫_ℝ := by
      rw [TestSpaceH1.derivLp_timeRev, WeakSpaceTimeH1.derivLp_timeRev,
        ← integral_timeRev_inner T ψ.derivLp w.derivLp]
    rw [h0, hT', htd, hdx] at hw
    rw [hev, hΨT]
    linarith
  · have hw := h (w.timeRev hT)
    have h0 : (w.timeRev hT).atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩ =
        w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩ := by
      simp only [TestSpaceH1.atL2_timeRev, sub_zero]
    have hT' : (w.timeRev hT).atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩ =
        w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩ := by
      simp only [TestSpaceH1.atL2_timeRev, sub_self]
    have hΨT : (ψ.timeRev hT).uCont ⟨T, right_mem_Icc.mpr hT.le⟩ =
        ψ.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ := by
      simp only [WeakSpaceTimeH1.timeRev_uCont_apply, sub_self]
    have htd : ∫ t in Set.Ioo (0 : ℝ) T,
          ⟪(ψ.timeRev hT).valueL2 t, (w.timeRev hT).timeDerivL2 t⟫_ℝ =
        -∫ t in Set.Ioo (0 : ℝ) T, ⟪ψ.valueL2 t, w.timeDerivL2 t⟫_ℝ := by
      rw [WeakSpaceTimeH1.valueL2_timeRev, TestSpaceH1.timeDerivL2_timeRev,
        integral_inner_neg_right, integral_timeRev_inner T ψ.valueL2 _,
        compMeasurePreserving_sub_left_involutive]
    have hdx : ∫ t in Set.Ioo (0 : ℝ) T, ⟪(ψ.timeRev hT).derivLp t, (w.timeRev hT).derivLp t⟫_ℝ =
        ∫ t in Set.Ioo (0 : ℝ) T, ⟪ψ.derivLp t, w.derivLp t⟫_ℝ := by
      rw [WeakSpaceTimeH1.derivLp_timeRev, TestSpaceH1.derivLp_timeRev,
        integral_timeRev_inner T ψ.derivLp _, compMeasurePreserving_sub_left_involutive]
    rw [hev, hΨT, h0, hT', htd, hdx] at hw
    linarith

/-- Strong solution of the nonlinear degenerate viscous Hamilton-Jacobi equation `\eqref{23}`:
$u_t - a u_{xx} + \frac{b}{q}|u_x|^q + d u_x + c u = G$ a.e. on $Q = (0,1) \times (0,T)$. -/
def IsVHJSol {a : ℝ → ℝ} {ha : IsDegenerateWeight a} (T q : ℝ) (b c d G : ℝ → ℝ → ℝ)
    (u : SpaceTimeH2H1 ha T) : Prop :=
  ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T),
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ((u.timeDerivL2 t : ℝ → ℝ) x) - ((u.aSecondDerivLp t : ℝ → ℝ) x) +
          (b x t / q) * |((u.derivLp t : ℝ → ℝ) x)| ^ q +
          d x t * ((u.derivLp t : ℝ → ℝ) x) +
          c x t * ((u.valueL2 t : ℝ → ℝ) x) =
        G x t

theorem isVHJSol_iff {a : ℝ → ℝ} {ha : IsDegenerateWeight a} (T q : ℝ) (b c d G : ℝ → ℝ → ℝ)
    (u : SpaceTimeH2H1 ha T) :
    IsVHJSol T q b c d G u ↔
      ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T),
        ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
          ((u.timeDerivL2 t : ℝ → ℝ) x) - ((u.aSecondDerivLp t : ℝ → ℝ) x) +
              (b x t / q) * |((u.derivLp t : ℝ → ℝ) x)| ^ q +
              d x t * ((u.derivLp t : ℝ → ℝ) x) +
              c x t * ((u.valueL2 t : ℝ → ℝ) x) =
            G x t :=
  Iff.rfl

end SolutionSpaces

end Papers.arxiv_2603_09509
