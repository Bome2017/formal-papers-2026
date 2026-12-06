module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schrotshamer, Bernd Kolar, Markus
   Schöberl, "Testing Backward-Flatness of Nonlinear Discrete-Time Systems", arXiv:2602.08385,
   https://arxiv.org/abs/2602.08385. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08385.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Academic Example: Plant, Associated System, and Algorithm 1 Sequences

Formalization of the academic example plant, its associated system, and the Algorithm 1
distribution sequences from Section 4 of Schrotshamer, Kolar, and Schöberl (`arXiv:2602.08385v1`).
See `AcademicExampleFlatness` for Section 4 (triangular normal form and flat representations) and
`AcademicExampleJacobians` for Section 4 (Example 2 Jacobians).

## Main declarations

- **Plant and associated system**: `academicF`, `academicG`, `academicΨx`, `academicΨu`,
  `academicF_def`, `academicG_def`, `academicΨx_def`, `academicΨu_def`, `academicPlant`,
  `academicPlant_f`, `academicPlant_domain`, `academicExtendedPlant`,
  `academicExtendedPlant_toDiscretePlant`, `academicExtendedPlant_associated_eq`,
  `academicEqState`, `academicEqInput`, `academicEqState_def`, `academicEqInput_def`,
  `academicPlant_isEquilibrium`, `academicExtendedPlant_isEquilibrium`.
- **Distribution sequences and Algorithm 1 conclusions**: `academicOrigSeq`, `academicOrigΔ1_def`,
  `academicOrigSeq_valid`, `academicOrigSeq_not_forward_flat`,
  `academicExtendedPlant_not_isForwardFlatAt`, `academicAssocRegSet`,
  `mem_academicAssocRegSet_iff`, `academicAssocΔ1_def`, `academicAssocΔ2_def`, `academicAssocSeq`,
  `academicAssocSeq_E`, `academicAssocSeq_D`, `academicAssocSeq_Δ`, `academicAssocSeq_dimE`,
  `academicAssocSeq_dimD`, `academicAssocSeq_dimΔ`, `academicAssocSeq_valid`,
  `academicAssocSeq_dimE3`, `academicAssocSeq_surj_regSet`,
  `academicAssocSeq_ker_const_rank`, `academicExtendedPlant_assoc_algorithm_witness`.

## Source correspondence & notes

- `main.tex` (`arXiv:2602.08385v1`, Section 4):
  `\label{ex:academic}`, `\label{eq:D_sequ_ex}`.
- The global smoothness of `D_1 = E_1` in `\label{eq:D_sequ_ex}` has denominator `z^4 + v^1`,
  so `academicAssocSeq_valid` holds on the open dense regular locus `z^4 + v^1 ≠ 0` (around any
  equilibrium `((c, 0, d, c), (c, 0))` with `c ≠ 0`), rather than at `(0, 0)`.
- `academicExtendedPlant_not_isForwardFlatAt` applies `dimE_eq_of_isForwardFlatAt` (the proved
  necessity direction of Theorem 1); all declarations in this module use standard Lean axioms only.
-/

public section
namespace Papers.arxiv_2602_08385
open Filter Function Matrix Set Topology
open scoped ContDiff

/-! ### 1. Academic Example Plant and Its Associated System -/
section PlantAndAssociated

/-- State update map `f(x, u) = (x^4, u^2, x^3 + x^2 x^4 + x^1 u^2, u^1)` of Example 1. -/
def academicF (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![x 3, u 1, x 2 + x 1 * x 3 + x 0 * u 1, u 0]

/-- Complementing extension map `g(x, u) = (x^1, x^2)` of Example 1. -/
def academicG (x : Fin 4 → ℝ) (_u : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0, x 1]

/-- Inverse state map `\psi_x(x^+, \zeta)` of Example 1. -/
def academicΨx (z : Fin 4 → ℝ) (v : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![v 0, v 1, z 2 - z 0 * v 1 - z 1 * v 0, z 0]

/-- Inverse input map `\psi_u(x^+, \zeta) = (x^{4,+}, x^{2,+})` of Example 1. -/
def academicΨu (z : Fin 4 → ℝ) (_v : Fin 2 → ℝ) : Fin 2 → ℝ := ![z 3, z 1]

private noncomputable def projX (i : Fin 4) : ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 2 → ℝ))
private noncomputable def projU (j : Fin 2) : ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) j).comp
    (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 2 → ℝ))
private theorem contDiffOn_projX (i : Fin 4) (s : Set ((Fin 4 → ℝ) × (Fin 2 → ℝ))) :
    ContDiffOn ℝ ∞ (fun q : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦ q.1 i) s := (projX i).contDiff.contDiffOn
private theorem contDiffOn_projU (j : Fin 2) (s : Set ((Fin 4 → ℝ) × (Fin 2 → ℝ))) :
    ContDiffOn ℝ ∞ (fun q : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦ q.2 j) s := (projU j).contDiff.contDiffOn
private noncomputable def academicFDiff (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![projX 3, projU 1,
    projX 2 + p.1 1 • projX 3 + p.1 3 • projX 1 + p.1 0 • projU 1 + p.2 1 • projX 0, projU 0]
private theorem hasFDerivAt_academicF (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    HasFDerivAt academicF.uncurry (academicFDiff p) p := by
  change HasFDerivAt (fun q : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦ academicF q.1 q.2) (academicFDiff p) p
  unfold academicFDiff; rw [hasFDerivAt_pi]; intro i; fin_cases i
  · exact (projX 3).hasFDerivAt
  · exact (projU 1).hasFDerivAt
  · refine ((((projX 2).hasFDerivAt (x := p)).add
        (((projX 1).hasFDerivAt (x := p)).mul ((projX 3).hasFDerivAt (x := p)))).add
        (((projX 0).hasFDerivAt (x := p)).mul ((projU 1).hasFDerivAt (x := p)))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ ?_; simp [projX, projU]; ring
  · exact (projU 0).hasFDerivAt

private theorem academicFDiff_apply (x : Fin 4 → ℝ) (u : Fin 2 → ℝ)
    (dx : Fin 4 → ℝ) (du : Fin 2 → ℝ) :
    academicFDiff (x, u) (dx, du) =
      ![dx 3, du 1, dx 2 + x 3 * dx 1 + x 1 * dx 3 + u 1 * dx 0 + x 0 * du 1, du 0] := by
  ext i; fin_cases i <;> simp [academicFDiff, projX, projU]; ring

private noncomputable def academicΨxDiff (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![projU 0, projU 1,
    projX 2 - p.1 0 • projU 1 - p.2 1 • projX 0 - p.1 1 • projU 0 - p.2 0 • projX 1, projX 0]

private theorem hasFDerivAt_academicΨx (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    HasFDerivAt academicΨx.uncurry (academicΨxDiff p) p := by
  change HasFDerivAt (fun q : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦ academicΨx q.1 q.2) (academicΨxDiff p) p
  unfold academicΨxDiff; rw [hasFDerivAt_pi]; intro i; fin_cases i
  · exact (projU 0).hasFDerivAt
  · exact (projU 1).hasFDerivAt
  · refine ((((projX 2).hasFDerivAt (x := p)).sub
        (((projX 0).hasFDerivAt (x := p)).mul ((projU 1).hasFDerivAt (x := p)))).sub
        (((projX 1).hasFDerivAt (x := p)).mul ((projU 0).hasFDerivAt (x := p)))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dz, dv⟩ ↦ ?_; simp [projX, projU]; ring
  · exact (projX 0).hasFDerivAt

private theorem academicΨxDiff_apply (z : Fin 4 → ℝ) (v : Fin 2 → ℝ)
    (dz : Fin 4 → ℝ) (dv : Fin 2 → ℝ) :
    academicΨxDiff (z, v) (dz, dv) =
      ![dv 0, dv 1, dz 2 - v 1 * dz 0 - v 0 * dz 1 - z 1 * dv 0 - z 0 * dv 1, dz 0] := by
  ext i; fin_cases i <;> simp [academicΨxDiff, projX, projU]; ring

/-- The discrete-time nonlinear plant of Example 1 on `Set.univ`. -/
noncomputable def academicPlant : DiscretePlant 4 2 where
  domain := Set.univ; isOpen_domain := isOpen_univ; f := academicF
  contDiffOn_f := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact contDiffOn_projX 3 _
    · exact contDiffOn_projU 1 _
    · exact ((contDiffOn_projX 2 _).add ((contDiffOn_projX 1 _).mul (contDiffOn_projX 3 _))).add
        ((contDiffOn_projX 0 _).mul (contDiffOn_projU 1 _))
    · exact contDiffOn_projU 0 _
  rank_jacU := fun x u _ ↦ by
    have hfu : HasFDerivAt (fun u' ↦ academicF x u')
        ((academicFDiff (x, u)).comp
          ((0 : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)))) u :=
      (hasFDerivAt_academicF (x, u)).comp u
        ((hasFDerivAt_const (𝕜 := ℝ) x u).prodMk (hasFDerivAt_id u))
    rw [rank_jacU_eq_m_iff_injective hfu.differentiableAt, hfu.fderiv]
    intro du₁ du₂ h
    have h0 := congrFun h 3; have h1 := congrFun h 1
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, academicFDiff_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_three] at h0 h1
    ext j; fin_cases j <;> assumption
  rank_jacXU := fun x u _ ↦ by
    have hf := hasFDerivAt_academicF (x, u)
    rw [rank_jacXU_eq_n_iff_surjective hf.differentiableAt, hf.fderiv]
    intro w
    refine ⟨(![0, 0, w 2 - x 1 * w 0 - x 0 * w 1, w 0], ![w 3, w 1]), ?_⟩
    rw [academicFDiff_apply]; ext i; fin_cases i <;> simp; ring

/-- Global diffeomorphic extension of `academicPlant` with `\zeta = (x^1, x^2)`. -/
noncomputable def academicExtendedPlant : ExtendedPlant 4 2 where
  toDiscretePlant := academicPlant; codomain := Set.univ; isOpen_codomain := isOpen_univ
  g := academicG; ψx := academicΨx; ψu := academicΨu
  contDiffOn_g := by
    rw [contDiffOn_pi]; intro j
    fin_cases j <;> simp [Function.uncurry, academicG, contDiffOn_projX]
  contDiffOn_ψx := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact contDiffOn_projU 0 _
    · exact contDiffOn_projU 1 _
    · exact ((contDiffOn_projX 2 _).sub ((contDiffOn_projX 0 _).mul (contDiffOn_projU 1 _))).sub
        ((contDiffOn_projX 1 _).mul (contDiffOn_projU 0 _))
    · exact contDiffOn_projX 0 _
  contDiffOn_ψu := by
    rw [contDiffOn_pi]; intro j
    fin_cases j <;> simp [Function.uncurry, academicΨu, contDiffOn_projX]
  maps_into := fun _ _ _ ↦ trivial; inv_maps_into := fun _ _ _ ↦ trivial
  left_inv := fun x u _ ↦ ⟨(by
    ext i; fin_cases i
    all_goals simp [academicPlant, academicF, academicG, academicΨx]
    ring),
    (by ext j; fin_cases j <;> simp [academicPlant, academicF, academicΨu])⟩
  right_inv := fun z v _ ↦ ⟨(by
    ext i; fin_cases i
    all_goals simp [academicPlant, academicF, academicΨx, academicΨu]
    ring),
    (by ext j; fin_cases j <;> simp [academicG, academicΨx])⟩

/-- State update map definition `academicF`. -/
theorem academicF_def : academicF = fun x u ↦ ![x 3, u 1, x 2 + x 1 * x 3 + x 0 * u 1, u 0] := by
  rfl

/-- Coordinate formula for `academicF x u`. -/
@[simp] theorem academicF_apply (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    academicF x u = ![x 3, u 1, x 2 + x 1 * x 3 + x 0 * u 1, u 0] := by rfl

/-- Complementing extension map definition `academicG`. -/
theorem academicG_def : academicG = fun x _u ↦ ![x 0, x 1] := by rfl

/-- Coordinate formula for `academicG x u`. -/
@[simp] theorem academicG_apply (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    academicG x u = ![x 0, x 1] := by rfl

/-- Inverse state map definition `academicΨx`. -/
theorem academicΨx_def :
    academicΨx = fun z v ↦ ![v 0, v 1, z 2 - z 0 * v 1 - z 1 * v 0, z 0] := by rfl

/-- Coordinate formula for `academicΨx z v`. -/
@[simp] theorem academicΨx_apply (z : Fin 4 → ℝ) (v : Fin 2 → ℝ) :
    academicΨx z v = ![v 0, v 1, z 2 - z 0 * v 1 - z 1 * v 0, z 0] := by rfl

/-- Inverse input map definition `academicΨu`. -/
theorem academicΨu_def : academicΨu = fun z _v ↦ ![z 3, z 1] := by rfl

/-- Coordinate formula for `academicΨu z v`. -/
@[simp] theorem academicΨu_apply (z : Fin 4 → ℝ) (v : Fin 2 → ℝ) :
    academicΨu z v = ![z 3, z 1] := by rfl

/-- Unapplied forward map of `academicPlant` equals `academicF`. -/
theorem academicPlant_f_def : academicPlant.f = academicF := by rfl

/-- Forward map of `academicPlant` equals `academicF`. -/
@[simp] theorem academicPlant_f (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    academicPlant.f x u = academicF x u := by rfl

/-- Domain of `academicPlant` is `Set.univ`. -/
@[simp] theorem academicPlant_domain : academicPlant.domain = Set.univ := by rfl

/-- Underlying discrete-time plant of `academicExtendedPlant` is `academicPlant`. -/
theorem academicExtendedPlant_toDiscretePlant :
    academicExtendedPlant.toDiscretePlant = academicPlant := by rfl

/-- Unapplied forward map of `academicExtendedPlant` equals `academicF`. -/
theorem academicExtendedPlant_f_def : academicExtendedPlant.f = academicF := by rfl

/-- Unapplied complementing extension map of `academicExtendedPlant` equals `academicG`. -/
theorem academicExtendedPlant_g_def : academicExtendedPlant.g = academicG := by rfl

/-- Unapplied inverse state map of `academicExtendedPlant` equals `academicΨx`. -/
theorem academicExtendedPlant_ψx_def : academicExtendedPlant.ψx = academicΨx := by rfl

/-- Unapplied inverse input map of `academicExtendedPlant` equals `academicΨu`. -/
theorem academicExtendedPlant_ψu_def : academicExtendedPlant.ψu = academicΨu := by rfl

/-- Forward map of `academicExtendedPlant` equals `academicF`. -/
@[simp] theorem academicExtendedPlant_f (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    academicExtendedPlant.f x u = academicF x u := by rfl

/-- Complementing extension map of `academicExtendedPlant` equals `academicG`. -/
@[simp] theorem academicExtendedPlant_g (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    academicExtendedPlant.g x u = academicG x u := by rfl

/-- Inverse state map of `academicExtendedPlant` equals `academicΨx`. -/
@[simp] theorem academicExtendedPlant_ψx (z : Fin 4 → ℝ) (v : Fin 2 → ℝ) :
    academicExtendedPlant.ψx z v = academicΨx z v := by rfl

/-- Inverse input map of `academicExtendedPlant` equals `academicΨu`. -/
@[simp] theorem academicExtendedPlant_ψu (z : Fin 4 → ℝ) (v : Fin 2 → ℝ) :
    academicExtendedPlant.ψu z v = academicΨu z v := by rfl

/-- Domain of `academicExtendedPlant` is `Set.univ`. -/
@[simp] theorem academicExtendedPlant_domain :
    academicExtendedPlant.domain = Set.univ := by rfl

/-- Codomain of `academicExtendedPlant` is `Set.univ`. -/
@[simp] theorem academicExtendedPlant_codomain :
    academicExtendedPlant.codomain = Set.univ := by rfl

/-- The associated system `academicExtendedPlant.associated` satisfies the exact mirrored
equations `\label{eq:sysEq_ex1_mirrored}`. -/
theorem academicExtendedPlant_associated_eq :
    (∀ z v, academicExtendedPlant.associated.f z v =
      ![v 0, v 1, z 2 - z 0 * v 1 - z 1 * v 0, z 0]) ∧
    (∀ z v, academicExtendedPlant.associated.g z v = ![z 3, z 1]) :=
  ⟨fun _ _ ↦ by rw [associated_f]; rfl, fun _ _ ↦ by rw [associated_g]; rfl⟩

/-- Parameterized family of equilibria `x_0 = (c, 0, d, c)` of `academicPlant`. -/
def academicEqState (c d : ℝ) : Fin 4 → ℝ := ![c, 0, d, c]

/-- Parameterized family of equilibrium inputs `u_0 = (c, 0)` of `academicPlant`. -/
def academicEqInput (c : ℝ) : Fin 2 → ℝ := ![c, 0]

/-- Definition equality for `academicEqState`. -/
theorem academicEqState_def : academicEqState = fun c d ↦ ![c, 0, d, c] := by rfl

/-- Coordinate formula for `academicEqState c d`. -/
@[simp] theorem academicEqState_apply (c d : ℝ) :
    academicEqState c d = ![c, 0, d, c] := by rfl

/-- Definition equality for `academicEqInput`. -/
theorem academicEqInput_def : academicEqInput = fun c ↦ ![c, 0] := by rfl

/-- Coordinate formula for `academicEqInput c`. -/
@[simp] theorem academicEqInput_apply (c : ℝ) :
    academicEqInput c = ![c, 0] := by rfl

/-- Every `(academicEqState c d, academicEqInput c)` is an equilibrium of `academicPlant`. -/
theorem academicPlant_isEquilibrium (c d : ℝ) :
    IsEquilibrium academicPlant (academicEqState c d) (academicEqInput c) := by
  rw [isEquilibrium_iff]
  refine ⟨trivial, ?_⟩
  ext i; fin_cases i <;> simp

/-- Every `(academicEqState c d, academicEqInput c)` is an equilibrium of
`academicExtendedPlant`. -/
theorem academicExtendedPlant_isEquilibrium (c d : ℝ) :
    IsEquilibrium academicExtendedPlant.toDiscretePlant
      (academicEqState c d) (academicEqInput c) :=
  academicPlant_isEquilibrium c d

end PlantAndAssociated

/-! ### 2. Algorithm 1 Distribution Sequences for Both Systems -/

section DistributionSequences

/-- Input distribution `E_0 = \mathrm{span}\{\partial_{u^1}, \partial_{u^2}\}`. -/
def academicOrigE0 : Submodule ℝ ((Fin 4 → ℝ) × (Fin 2 → ℝ)) :=
  Submodule.span ℝ (Set.range (fun j : Fin 2 ↦ ((0 : Fin 4 → ℝ), Pi.single j 1)))

/-- Stabilized distribution
`E_{k+1} = \mathrm{span}\{\partial_{u^1}, \partial_{u^2}, \partial_{x^4}\}` of the original
system. -/
def academicOrigE1 : Submodule ℝ ((Fin 4 → ℝ) × (Fin 2 → ℝ)) :=
  Submodule.span ℝ
    (Set.range (![((0 : Fin 4 → ℝ), Pi.single 0 1), ((0 : Fin 4 → ℝ), Pi.single 1 1),
      (Pi.single (3 : Fin 4) 1, (0 : Fin 2 → ℝ))]))

/-- Largest projectable subdistribution `D_k = \mathrm{span}\{\partial_{u^1}\}` of the original
system. -/
def academicOrigD0 : Submodule ℝ ((Fin 4 → ℝ) × (Fin 2 → ℝ)) :=
  Submodule.span ℝ {((0 : Fin 4 → ℝ), Pi.single 0 1)}

/-- Pushforward distribution `\Delta_{k+1} = \mathrm{span}\{\partial_{x^4}\}` of the original
system. -/
def academicOrigΔ1 : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ {Pi.single (3 : Fin 4) 1}

/-- Definition equality for `academicOrigE0`. -/
theorem academicOrigE0_def :
    academicOrigE0 =
      Submodule.span ℝ (Set.range (fun j : Fin 2 ↦ ((0 : Fin 4 → ℝ), Pi.single j 1))) := by
  rfl

/-- Definition equality for `academicOrigE1`. -/
theorem academicOrigE1_def :
    academicOrigE1 =
      Submodule.span ℝ
        (Set.range (![((0 : Fin 4 → ℝ), Pi.single 0 1), ((0 : Fin 4 → ℝ), Pi.single 1 1),
          (Pi.single (3 : Fin 4) 1, (0 : Fin 2 → ℝ))])) := by
  rfl

/-- Definition equality for `academicOrigD0`. -/
theorem academicOrigD0_def :
    academicOrigD0 = Submodule.span ℝ {((0 : Fin 4 → ℝ), Pi.single 0 1)} := by rfl

/-- Definition equality for `academicOrigΔ1`. -/
theorem academicOrigΔ1_def :
    academicOrigΔ1 = Submodule.span ℝ {Pi.single (3 : Fin 4) 1} := by rfl

/-- Algorithm 1 distribution sequence for the original system. -/
def academicOrigSeq : AlgorithmStep 4 2 where
  E k _ := match k with | 0 => academicOrigE0 | _ + 1 => academicOrigE1
  D _ _ := academicOrigD0
  Δ k _ := match k with | 0 => ⊥ | _ + 1 => academicOrigΔ1
  dimE k := match k with | 0 => 2 | _ + 1 => 3
  dimD _ := 1
  dimΔ k := match k with | 0 => 0 | _ + 1 => 1

/-- Formula for the `E_k` distributions of `academicOrigSeq`. -/
theorem academicOrigSeq_E (k : ℕ) (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicOrigSeq.E k p = if k = 0 then academicOrigE0 else academicOrigE1 := by
  cases k <;> rfl

/-- Initial distribution `E_0` of `academicOrigSeq`. -/
@[simp] theorem academicOrigSeq_E_zero (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicOrigSeq.E 0 p = academicOrigE0 := by rfl

/-- Stabilized distributions `E_{k+1}` of `academicOrigSeq`. -/
@[simp] theorem academicOrigSeq_E_succ (k : ℕ) (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicOrigSeq.E (k + 1) p = academicOrigE1 := by rfl

/-- Projectable subdistributions `D_k` of `academicOrigSeq`. -/
@[simp] theorem academicOrigSeq_D (k : ℕ) (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicOrigSeq.D k p = academicOrigD0 := by rfl

/-- Formula for the `\Delta_k` distributions of `academicOrigSeq`. -/
theorem academicOrigSeq_Δ (k : ℕ) (x : Fin 4 → ℝ) :
    academicOrigSeq.Δ k x = if k = 0 then ⊥ else academicOrigΔ1 := by
  cases k <;> rfl

/-- Initial pushforward distribution `\Delta_0` of `academicOrigSeq`. -/
@[simp] theorem academicOrigSeq_Δ_zero (x : Fin 4 → ℝ) :
    academicOrigSeq.Δ 0 x = ⊥ := by rfl

/-- Pushforward distributions `\Delta_{k+1}` of `academicOrigSeq`. -/
@[simp] theorem academicOrigSeq_Δ_succ (k : ℕ) (x : Fin 4 → ℝ) :
    academicOrigSeq.Δ (k + 1) x = academicOrigΔ1 := by rfl

/-- Rank formula for `academicOrigSeq.dimE`. -/
theorem academicOrigSeq_dimE (k : ℕ) :
    academicOrigSeq.dimE k = if k = 0 then 2 else 3 := by
  cases k <;> rfl

/-- Initial rank `dim(E_0)` of `academicOrigSeq`. -/
@[simp] theorem academicOrigSeq_dimE_zero : academicOrigSeq.dimE 0 = 2 := by rfl

/-- Stabilized ranks `dim(E_{k+1})` of `academicOrigSeq`. -/
@[simp] theorem academicOrigSeq_dimE_succ (k : ℕ) : academicOrigSeq.dimE (k + 1) = 3 := by rfl

/-- Rank of `D_k` in `academicOrigSeq`. -/
@[simp] theorem academicOrigSeq_dimD (k : ℕ) : academicOrigSeq.dimD k = 1 := by rfl

/-- Rank formula for `academicOrigSeq.dimΔ`. -/
theorem academicOrigSeq_dimΔ (k : ℕ) :
    academicOrigSeq.dimΔ k = if k = 0 then 0 else 1 := by
  cases k <;> rfl

/-- Initial rank `dim(\Delta_0)` of `academicOrigSeq`. -/
@[simp] theorem academicOrigSeq_dimΔ_zero : academicOrigSeq.dimΔ 0 = 0 := by rfl

/-- Pushforward ranks `dim(\Delta_{k+1})` of `academicOrigSeq`. -/
@[simp] theorem academicOrigSeq_dimΔ_succ (k : ℕ) : academicOrigSeq.dimΔ (k + 1) = 1 := by rfl

/-- The original system's Algorithm 1 sequence stabilizes at `dim(E_k) = 3 ≠ 6`, hence fails the
forward-flatness rank criterion. -/
theorem academicOrigSeq_not_forward_flat (k : ℕ) : academicOrigSeq.dimE k ≠ 4 + 2 := by
  cases k <;> simp

private theorem mem_origE_dx_zero {k : ℕ} {p : (Fin 4 → ℝ) × (Fin 2 → ℝ)}
    {v : (Fin 4 → ℝ) × (Fin 2 → ℝ)} (hv : v ∈ academicOrigSeq.E k p) :
    v.1 0 = 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0 := by
  cases k with
  | zero =>
    change v ∈ academicOrigE0 at hv
    rw [academicOrigE0, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv; simp
  | succ k =>
    change v ∈ academicOrigE1 at hv
    rw [academicOrigE1, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv; simp [Fin.sum_univ_three]

private theorem mem_ball_perturb_state {U' : Set ((Fin 4 → ℝ) × (Fin 2 → ℝ))}
    {p₀ : (Fin 4 → ℝ) × (Fin 2 → ℝ)} {δ a : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball p₀ δ ⊆ U') (i : Fin 4) (hi : i ≠ 2) :
    let r : ℝ := δ / (2 * (1 + |a|))
    (p₀.1 + r • Pi.single i 1 - (r * a) • Pi.single 2 1, p₀.2) ∈ U' := by
  intro r; have hr_pos : 0 < r := div_pos hδ (by positivity)
  apply hball; rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  dsimp only; rw [dist_pi_lt_iff hδ]; intro idx
  by_cases hidx2 : idx = 2
  · subst hidx2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi.symm,
      Pi.single_eq_same, smul_eq_mul, mul_zero, add_zero, mul_one, dist_self_sub_left,
      Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
    have hmul : r * |a| < r * (2 * (1 + |a|)) :=
      mul_lt_mul_of_pos_left (by linarith [abs_nonneg a]) hr_pos
    rwa [div_mul_cancel₀ _ (by positivity)] at hmul
  · by_cases hidxi : idx = i
    · subst hidxi; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hidx2, smul_eq_mul, mul_zero, sub_zero, mul_one,
        dist_self_add_left, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact div_lt_self hδ (by linarith [abs_nonneg a] : 1 < 2 * (1 + |a|))
    · simp [hidxi, hidx2, hδ]

/-- Verification of Algorithm 1 on `Set.univ` for the original system. -/
theorem academicOrigSeq_valid :
    AlgorithmSequenceOn Set.univ Set.univ academicExtendedPlant.f academicOrigSeq := by
  rw [algorithmSequenceOn_iff]
  refine ⟨isOpen_univ, isOpen_univ, fun _ _ ↦ ⟨trivial, trivial⟩, rfl, fun _ _ ↦ rfl, fun k ↦ ?_⟩
  have hprojD : ProjectableDistributionOn Set.univ Set.univ academicExtendedPlant.f
      (academicOrigSeq.D k) (academicOrigSeq.dimD k) := by
    rw [projectableDistributionOn_iff]
    refine ⟨isOpen_univ, isOpen_univ, fun _ _ ↦ ((0 : Fin 4 → ℝ), Pi.single 0 1), fun _ ↦ ?_, ?_⟩
    · rw [projectableVectorFieldOn_iff]
      refine ⟨contDiffOn_const, fun _ ↦ Pi.single (3 : Fin 4) 1, contDiffOn_const,
        fun p _ ↦ ⟨trivial, ?_⟩⟩
      change fderiv ℝ academicF.uncurry p ((0 : Fin 4 → ℝ), Pi.single 0 1) = Pi.single 3 1
      rw [(hasFDerivAt_academicF p).fderiv, academicFDiff_apply]; ext i; fin_cases i <;> simp
    · intro _ _; refine ⟨?_, by simp [academicOrigSeq, academicOrigD0]⟩
      dsimp only [academicOrigSeq]; rw [Fintype.linearIndependent_iff]; intro c hc i
      have h0 : c 0 = 0 := by simpa using congrFun (congrArg Prod.snd hc) 0
      exact Subsingleton.elim i 0 ▸ h0
  have hsubE : ∀ p ∈ (Set.univ : Set ((Fin 4 → ℝ) × (Fin 2 → ℝ))),
      academicOrigSeq.D k p ≤ academicOrigSeq.E k p := fun _ _ ↦ by
    dsimp only [academicOrigSeq, academicOrigD0]
    rw [Submodule.span_singleton_le_iff_mem]
    cases k with
    | zero => exact Submodule.subset_span ⟨0, rfl⟩
    | succ => exact Submodule.subset_span ⟨0, rfl⟩
  rw [isLargestProjectableSubdistOn_iff, isSmoothDistributionOn_iff]
  refine ⟨⟨hprojD, hsubE, ?_⟩, ?_, ?_, by cases k <;> rfl, ?_⟩
  · intro U' _ D' d' _ hU' _ _ hD' hD'E p₀ hp₀
    rw [projectableDistributionOn_iff] at hD'
    obtain ⟨_, _, v', hv'_proj, hv'_span⟩ := hD'
    rw [(hv'_span p₀ hp₀).2, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    have hv'_i := hv'_proj i
    rw [projectableVectorFieldOn_iff] at hv'_i
    obtain ⟨_, w, _, hw⟩ := hv'_i
    have hv_prop : ∀ p ∈ U', ((v' i p).1 0 = 0 ∧ (v' i p).1 1 = 0 ∧ (v' i p).1 2 = 0) ∧
        fderiv ℝ academicF.uncurry p (v' i p) = w (academicF p.1 p.2) := fun p hp ↦
      ⟨mem_origE_dx_zero (hD'E p hp ((hv'_span p hp).2 ▸ Submodule.subset_span ⟨i, rfl⟩)),
        (hw p hp).2⟩
    have hrel : ∀ p ∈ U',
        p.1 1 * (w (academicF p.1 p.2)) 0 + p.1 0 * (w (academicF p.1 p.2)) 1 =
          (w (academicF p.1 p.2)) 2 := fun p hp ↦ by
      obtain ⟨⟨h0, h1, h2⟩, hfp⟩ := hv_prop p hp
      rw [(hasFDerivAt_academicF p).fderiv, academicFDiff_apply] at hfp
      have hc0 := congrFun hfp 0; have hc1 := congrFun hfp 1; have hc2 := congrFun hfp 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h0, h1, h2,
        mul_zero, add_zero, zero_add] at hc0 hc1 hc2
      rw [← hc0, ← hc1, ← hc2]; rfl
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU' p₀ hp₀
    have hw_coord_eq : ∀ j : Fin 2, (w (academicF p₀.1 p₀.2)) (j.castAdd 2) = 0 := by
      intro j
      let idx : Fin 4 := if j = 0 then 1 else 0
      let a : ℝ := if j = 0 then p₀.1 3 else p₀.2 1
      let r : ℝ := δ / (2 * (1 + |a|))
      have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
      let x' : Fin 4 → ℝ := p₀.1 + r • Pi.single idx 1 - (r * a) • Pi.single 2 1
      have hx'_mem : (x', p₀.2) ∈ U' :=
        mem_ball_perturb_state hδ_pos hball idx (by fin_cases j <;> decide)
      have hf_eq : academicF x' p₀.2 = academicF p₀.1 p₀.2 := by
        ext k'; fin_cases j <;> fin_cases k' <;> simp [academicF, x', idx, a] <;> ring
      have h1 := hrel p₀ hp₀; have h2 := hrel (x', p₀.2) hx'_mem; rw [hf_eq] at h2; dsimp only at h2
      fin_cases j
      · dsimp
        have hx'0 : x' 0 = p₀.1 0 := by simp [x', idx]
        have hx'1 : x' 1 = p₀.1 1 + r := by simp [x', idx]
        rw [hx'0, hx'1] at h2
        exact (mul_eq_zero.mp (by linarith : r * _ = 0)).resolve_left hr_pos.ne'
      · dsimp
        have hx'0 : x' 0 = p₀.1 0 + r := by simp [x', idx]
        have hx'1 : x' 1 = p₀.1 1 := by simp [x', idx]
        rw [hx'0, hx'1] at h2
        exact (mul_eq_zero.mp (by linarith : r * _ = 0)).resolve_left hr_pos.ne'
    obtain ⟨⟨hd0, hd1, hd2⟩, hfp0⟩ := hv_prop p₀ hp₀
    rw [(hasFDerivAt_academicF p₀).fderiv, academicFDiff_apply] at hfp0
    have hd3 : (v' i p₀).1 3 = 0 := (congrFun hfp0 0).trans (hw_coord_eq 0)
    have hdu1 : (v' i p₀).2 1 = 0 := (congrFun hfp0 1).trans (hw_coord_eq 1)
    have hvec : v' i p₀ = (v' i p₀).2 0 • ((0 : Fin 4 → ℝ), Pi.single 0 1) := by
      ext1 <;> [ext idx; ext j] <;> [fin_cases idx; fin_cases j] <;> simp [hd0, hd1, hd2, hd3, hdu1]
    change v' i p₀ ∈ academicOrigD0; rw [hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · refine ⟨isOpen_univ, fun _ _ ↦ Pi.single (3 : Fin 4) 1, fun _ ↦ contDiffOn_const, fun _ _ ↦ ?_⟩
    refine ⟨?_, by simp [academicOrigSeq, academicOrigΔ1]⟩
    dsimp only [academicOrigSeq]; rw [Fintype.linearIndependent_iff]; intro c hc i
    exact Subsingleton.elim i 0 ▸ (by simpa using congrFun hc 3 : c 0 = 0)
  · intro p _
    change academicOrigΔ1 = Submodule.map (fderiv ℝ academicF.uncurry p : _ →ₗ[ℝ] _) academicOrigD0
    rw [academicOrigΔ1, academicOrigD0, Submodule.map_span, Set.image_singleton]; congr 2; symm
    change fderiv ℝ academicF.uncurry p ((0 : Fin 4 → ℝ), Pi.single 0 1) = Pi.single 3 1
    rw [(hasFDerivAt_academicF p).fderiv, academicFDiff_apply]; ext i; fin_cases i <;> simp
  · intro p _
    change academicOrigE1 =
      Submodule.comap (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 2 → ℝ) : _ →ₗ[ℝ] _) academicOrigΔ1
    refine le_antisymm (by
      rw [academicOrigE1, Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      fin_cases idx <;> simp [academicOrigΔ1]) ?_
    rintro ⟨dx, du⟩ hmem
    simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_fst'] at hmem
    rw [academicOrigΔ1, Submodule.mem_span_singleton] at hmem; obtain ⟨c, hc⟩ := hmem
    rw [academicOrigE1, Submodule.mem_span_range_iff_exists_fun]; refine ⟨![du 0, du 1, c], ?_⟩
    ext1 <;> [ext i; ext j] <;> [fin_cases i; fin_cases j] <;> simp [Fin.sum_univ_three, ← hc]

/-- Regular open dense locus `z^4 + v^1 ≠ 0` where `D_1 = E_1` is globally projectable. -/
def academicAssocRegSet : Set ((Fin 4 → ℝ) × (Fin 2 → ℝ)) := { p | p.1 3 + p.2 0 ≠ 0 }

/-- Definition equality for `academicAssocRegSet`. -/
theorem academicAssocRegSet_def :
    academicAssocRegSet = { p : (Fin 4 → ℝ) × (Fin 2 → ℝ) | p.1 3 + p.2 0 ≠ 0 } := by
  rfl

/-- Membership characterization of `academicAssocRegSet`: `z^4 + v^1 ≠ 0`. -/
@[simp] theorem mem_academicAssocRegSet_iff (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    p ∈ academicAssocRegSet ↔ p.1 3 + p.2 0 ≠ 0 := by
  rfl

/-- The regular locus `academicAssocRegSet` is open in `ℝ^4 × ℝ^2`. -/
theorem isOpen_academicAssocRegSet : IsOpen academicAssocRegSet :=
  ((continuous_apply (3 : Fin 4)).comp continuous_fst |>.add
    ((continuous_apply (0 : Fin 2)).comp continuous_snd)).isOpen_preimage _ isOpen_ne

/-- Distribution
`E_1 = \mathrm{span}\{\partial_{z^2} - z^4 \partial_{z^3}, \partial_{v^1}, \partial_{v^2}\}`
of the associated system. -/
def academicAssocE1 (z : Fin 4 → ℝ) : Submodule ℝ ((Fin 4 → ℝ) × (Fin 2 → ℝ)) :=
  Submodule.span ℝ (Set.range ![((![0, 1, -z 3, 0] : Fin 4 → ℝ), (0 : Fin 2 → ℝ)),
    ((0 : Fin 4 → ℝ), Pi.single 0 1), ((0 : Fin 4 → ℝ), Pi.single 1 1)])

/-- Distribution
`E_2 = \mathrm{span}\{\partial_{z^1}, \partial_{z^2}, \partial_{z^3},`
`\partial_{v^1}, \partial_{v^2}\}` of the associated system. -/
def academicAssocE2 : Submodule ℝ ((Fin 4 → ℝ) × (Fin 2 → ℝ)) :=
  Submodule.span ℝ (Set.range ![(Pi.single (0 : Fin 4) 1, (0 : Fin 2 → ℝ)),
    (Pi.single (1 : Fin 4) 1, (0 : Fin 2 → ℝ)), (Pi.single (2 : Fin 4) 1, (0 : Fin 2 → ℝ)),
    ((0 : Fin 4 → ℝ), Pi.single 0 1), ((0 : Fin 4 → ℝ), Pi.single 1 1)])

/-- Subdistribution `D_0 = \mathrm{span}\{\partial_{v^2}\}` of the associated system. -/
def academicAssocD0 : Submodule ℝ ((Fin 4 → ℝ) × (Fin 2 → ℝ)) :=
  Submodule.span ℝ {((0 : Fin 4 → ℝ), Pi.single 1 1)}

/-- Pushforward distribution `\Delta_1 = \mathrm{span}\{\partial_{z^2} - z^4 \partial_{z^3}\}`
of the associated system. -/
def academicAssocΔ1 (z : Fin 4 → ℝ) : Submodule ℝ (Fin 4 → ℝ) :=
  Submodule.span ℝ {(![0, 1, -z 3, 0] : Fin 4 → ℝ)}

/-- Pushforward distribution
`\Delta_2 = \mathrm{span}\{\partial_{z^1}, \partial_{z^2}, \partial_{z^3}\}`
of the associated system. -/
def academicAssocΔ2 : Submodule ℝ (Fin 4 → ℝ) :=
  Submodule.span ℝ (Set.range ![Pi.single (0 : Fin 4) 1, Pi.single (1 : Fin 4) 1,
    Pi.single (2 : Fin 4) 1])

/-- Definition equality for `academicAssocE1`. -/
theorem academicAssocE1_def :
    academicAssocE1 = fun z : Fin 4 → ℝ ↦
      Submodule.span ℝ (Set.range ![((![0, 1, -z 3, 0] : Fin 4 → ℝ), (0 : Fin 2 → ℝ)),
        ((0 : Fin 4 → ℝ), Pi.single 0 1), ((0 : Fin 4 → ℝ), Pi.single 1 1)]) := by
  rfl

/-- Definition equality for `academicAssocE2`. -/
theorem academicAssocE2_def :
    academicAssocE2 =
      Submodule.span ℝ (Set.range ![(Pi.single (0 : Fin 4) 1, (0 : Fin 2 → ℝ)),
        (Pi.single (1 : Fin 4) 1, (0 : Fin 2 → ℝ)), (Pi.single (2 : Fin 4) 1, (0 : Fin 2 → ℝ)),
        ((0 : Fin 4 → ℝ), Pi.single 0 1), ((0 : Fin 4 → ℝ), Pi.single 1 1)]) := by
  rfl

/-- Definition equality for `academicAssocD0`. -/
theorem academicAssocD0_def :
    academicAssocD0 = Submodule.span ℝ {((0 : Fin 4 → ℝ), Pi.single 1 1)} := by rfl

/-- Definition equality for `academicAssocΔ1`. -/
theorem academicAssocΔ1_def :
    academicAssocΔ1 = fun z : Fin 4 → ℝ ↦ Submodule.span ℝ {(![0, 1, -z 3, 0] : Fin 4 → ℝ)} := by
  rfl

/-- Definition equality for `academicAssocΔ2`. -/
theorem academicAssocΔ2_def :
    academicAssocΔ2 =
      Submodule.span ℝ (Set.range ![Pi.single (0 : Fin 4) 1, Pi.single (1 : Fin 4) 1,
        Pi.single (2 : Fin 4) 1]) := by
  rfl

/-- Algorithm 1 distribution sequence for the
associated system. -/
def academicAssocSeq : AlgorithmStep 4 2 where
  E k p := match k with
    | 0 => academicOrigE0 | 1 => academicAssocE1 p.1 | 2 => academicAssocE2 | _ + 3 => ⊤
  D k p := match k with
    | 0 => academicAssocD0 | 1 => academicAssocE1 p.1 | 2 => academicAssocE2 | _ + 3 => ⊤
  Δ k z := match k with
    | 0 => ⊥ | 1 => academicAssocΔ1 z | 2 => academicAssocΔ2 | _ + 3 => ⊤
  dimE k := match k with | 0 => 2 | 1 => 3 | 2 => 5 | _ + 3 => 6
  dimD k := match k with | 0 => 1 | 1 => 3 | 2 => 5 | _ + 3 => 6
  dimΔ k := match k with | 0 => 0 | 1 => 1 | 2 => 3 | _ + 3 => 4

/-- Formula for the `E_k` distributions of `academicAssocSeq`. -/
theorem academicAssocSeq_E (k : ℕ) (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.E k p =
      if k = 0 then academicOrigE0
      else if k = 1 then academicAssocE1 p.1
      else if k = 2 then academicAssocE2
      else ⊤ := by
  rcases k with _ | _ | _ | k <;> rfl

/-- Step `k = 0` distribution `E_0` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_E_zero (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.E 0 p = academicOrigE0 := by rfl

/-- Step `k = 1` distribution `E_1` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_E_one (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.E 1 p = academicAssocE1 p.1 := by rfl

/-- Step `k = 2` distribution `E_2` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_E_two (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.E 2 p = academicAssocE2 := by rfl

/-- Stabilized distributions `E_{k+3}` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_E_add_three (k : ℕ) (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.E (k + 3) p = ⊤ := by rfl

/-- Stabilized distributions `E_k` of `academicAssocSeq` for `k ≥ 3`. -/
theorem academicAssocSeq_E_of_three_le {k : ℕ} (hk : 3 ≤ k) (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.E k p = ⊤ := by
  rcases k with _ | _ | _ | k <;> [omega; omega; omega; rfl]

/-- Formula for the `D_k` distributions of `academicAssocSeq`. -/
theorem academicAssocSeq_D (k : ℕ) (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.D k p =
      if k = 0 then academicAssocD0
      else if k = 1 then academicAssocE1 p.1
      else if k = 2 then academicAssocE2
      else ⊤ := by
  rcases k with _ | _ | _ | k <;> rfl

/-- Step `k = 0` subdistribution `D_0` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_D_zero (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.D 0 p = academicAssocD0 := by rfl

/-- Step `k = 1` subdistribution `D_1` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_D_one (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.D 1 p = academicAssocE1 p.1 := by rfl

/-- Step `k = 2` subdistribution `D_2` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_D_two (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.D 2 p = academicAssocE2 := by rfl

/-- Stabilized subdistributions `D_{k+3}` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_D_add_three (k : ℕ) (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.D (k + 3) p = ⊤ := by rfl

/-- Stabilized subdistributions `D_k` of `academicAssocSeq` for `k ≥ 3`. -/
theorem academicAssocSeq_D_of_three_le {k : ℕ} (hk : 3 ≤ k) (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    academicAssocSeq.D k p = ⊤ := by
  rcases k with _ | _ | _ | k <;> [omega; omega; omega; rfl]

/-- Formula for the `\Delta_k` distributions of `academicAssocSeq`. -/
theorem academicAssocSeq_Δ (k : ℕ) (z : Fin 4 → ℝ) :
    academicAssocSeq.Δ k z =
      if k = 0 then ⊥
      else if k = 1 then academicAssocΔ1 z
      else if k = 2 then academicAssocΔ2
      else ⊤ := by
  rcases k with _ | _ | _ | k <;> rfl

/-- Step `k = 0` pushforward distribution `\Delta_0` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_Δ_zero (z : Fin 4 → ℝ) :
    academicAssocSeq.Δ 0 z = ⊥ := by rfl

/-- Step `k = 1` pushforward distribution `\Delta_1` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_Δ_one (z : Fin 4 → ℝ) :
    academicAssocSeq.Δ 1 z = academicAssocΔ1 z := by rfl

/-- Step `k = 2` pushforward distribution `\Delta_2` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_Δ_two (z : Fin 4 → ℝ) :
    academicAssocSeq.Δ 2 z = academicAssocΔ2 := by rfl

/-- Stabilized pushforward distributions `\Delta_{k+3}` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_Δ_add_three (k : ℕ) (z : Fin 4 → ℝ) :
    academicAssocSeq.Δ (k + 3) z = ⊤ := by rfl

/-- Stabilized pushforward distributions `\Delta_k` of `academicAssocSeq` for `k ≥ 3`. -/
theorem academicAssocSeq_Δ_of_three_le {k : ℕ} (hk : 3 ≤ k) (z : Fin 4 → ℝ) :
    academicAssocSeq.Δ k z = ⊤ := by
  rcases k with _ | _ | _ | k <;> [omega; omega; omega; rfl]

/-- Rank formula for `academicAssocSeq.dimE`. -/
theorem academicAssocSeq_dimE (k : ℕ) :
    academicAssocSeq.dimE k = if k = 0 then 2 else if k = 1 then 3 else if k = 2 then 5 else 6 := by
  rcases k with _ | _ | _ | k <;> rfl

/-- Initial rank `dim(E_0)` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimE_zero : academicAssocSeq.dimE 0 = 2 := by rfl

/-- Step `k = 1` rank `dim(E_1)` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimE_one : academicAssocSeq.dimE 1 = 3 := by rfl

/-- Step `k = 2` rank `dim(E_2)` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimE_two : academicAssocSeq.dimE 2 = 5 := by rfl

/-- Stabilized ranks `dim(E_{k+3})` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimE_add_three (k : ℕ) : academicAssocSeq.dimE (k + 3) = 6 := by
  rfl

/-- Stabilized ranks `dim(E_k)` of `academicAssocSeq` for `k ≥ 3`. -/
theorem academicAssocSeq_dimE_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    academicAssocSeq.dimE k = 6 := by
  rcases k with _ | _ | _ | k <;> [omega; omega; omega; rfl]

/-- Rank formula for `academicAssocSeq.dimD`. -/
theorem academicAssocSeq_dimD (k : ℕ) :
    academicAssocSeq.dimD k = if k = 0 then 1 else if k = 1 then 3 else if k = 2 then 5 else 6 := by
  rcases k with _ | _ | _ | k <;> rfl

/-- Step `k = 0` rank `dim(D_0)` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimD_zero : academicAssocSeq.dimD 0 = 1 := by rfl

/-- Step `k = 1` rank `dim(D_1)` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimD_one : academicAssocSeq.dimD 1 = 3 := by rfl

/-- Step `k = 2` rank `dim(D_2)` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimD_two : academicAssocSeq.dimD 2 = 5 := by rfl

/-- Stabilized ranks `dim(D_{k+3})` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimD_add_three (k : ℕ) : academicAssocSeq.dimD (k + 3) = 6 := by
  rfl

/-- Stabilized ranks `dim(D_k)` of `academicAssocSeq` for `k ≥ 3`. -/
theorem academicAssocSeq_dimD_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    academicAssocSeq.dimD k = 6 := by
  rcases k with _ | _ | _ | k <;> [omega; omega; omega; rfl]

/-- Rank formula for `academicAssocSeq.dimΔ`. -/
theorem academicAssocSeq_dimΔ (k : ℕ) :
    academicAssocSeq.dimΔ k = if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 3 else 4 := by
  rcases k with _ | _ | _ | k <;> rfl

/-- Initial rank `dim(\Delta_0)` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimΔ_zero : academicAssocSeq.dimΔ 0 = 0 := by rfl

/-- Step `k = 1` rank `dim(\Delta_1)` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimΔ_one : academicAssocSeq.dimΔ 1 = 1 := by rfl

/-- Step `k = 2` rank `dim(\Delta_2)` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimΔ_two : academicAssocSeq.dimΔ 2 = 3 := by rfl

/-- Stabilized ranks `dim(\Delta_{k+3})` of `academicAssocSeq`. -/
@[simp] theorem academicAssocSeq_dimΔ_add_three (k : ℕ) : academicAssocSeq.dimΔ (k + 3) = 4 := by
  rfl

/-- Stabilized ranks `dim(\Delta_k)` of `academicAssocSeq` for `k ≥ 3`. -/
theorem academicAssocSeq_dimΔ_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    academicAssocSeq.dimΔ k = 4 := by
  rcases k with _ | _ | _ | k <;> [omega; omega; omega; rfl]

/-- At step `k = 3`, `dim(E_3) = 6 = n + m`, establishing forward-flatness of the associated
system by Theorem 1. -/
theorem academicAssocSeq_dimE3 : academicAssocSeq.dimE 3 = 4 + 2 := by rfl

private theorem contDiffOn_negCoord3 :
    ContDiffOn ℝ ∞ (fun z : Fin 4 → ℝ ↦ (![0, 1, -z 3, 0] : Fin 4 → ℝ)) Set.univ := by
  rw [contDiffOn_pi]; intro i
  fin_cases i <;> first | exact contDiffOn_const | exact ((ContinuousLinearMap.proj (R := ℝ)
    (ι := Fin 4) (φ := fun _ ↦ ℝ) 3).contDiff.contDiffOn).neg

private theorem projDist_assocE1 :
    ProjectableDistributionOn academicAssocRegSet Set.univ academicΨx
      (fun p ↦ academicAssocE1 p.1) 3 := by
  let v : Fin 3 → (Fin 4 → ℝ) × (Fin 2 → ℝ) → (Fin 4 → ℝ) × (Fin 2 → ℝ) :=
    ![fun _ ↦ ((0 : Fin 4 → ℝ), Pi.single 1 1),
      fun p ↦ ((0 : Fin 4 → ℝ), Pi.single 0 1) -
        (p.1 1 / (p.1 3 + p.2 0)) • ((![0, 1, -p.1 3, 0] : Fin 4 → ℝ), (0 : Fin 2 → ℝ)),
      fun p ↦ (-(1 / (p.1 3 + p.2 0))) • ((![0, 1, -p.1 3, 0] : Fin 4 → ℝ), (0 : Fin 2 → ℝ))]
  let w : Fin 3 → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
    ![fun z ↦ ![0, 1, -z 3, 0], fun _ ↦ ![1, 0, 0, 0], fun _ ↦ ![0, 0, 1, 0]]
  have hden : ContDiffOn ℝ ∞ (fun p ↦ p.1 3 + p.2 0) academicAssocRegSet :=
    (contDiffOn_projX 3 _).add (contDiffOn_projU 0 _)
  have hgen : ContDiffOn ℝ ∞
      (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦ ((![0, 1, -p.1 3, 0] : Fin 4 → ℝ), (0 : Fin 2 → ℝ)))
      academicAssocRegSet := ContDiffOn.prodMk (by
        rw [contDiffOn_pi]; intro i
        fin_cases i <;> simp [contDiffOn_const, (contDiffOn_projX 3 _).neg])
      contDiffOn_const
  rw [projectableDistributionOn_iff]
  refine ⟨isOpen_academicAssocRegSet, isOpen_univ, v, fun idx ↦ ?_, fun p hp ↦ ?_⟩
  · rw [projectableVectorFieldOn_iff]
    refine ⟨?_, w idx, ?_, fun p hp ↦ ⟨trivial, ?_⟩⟩
    · fin_cases idx
      · exact contDiffOn_const
      · exact contDiffOn_const.sub (((contDiffOn_projX 1 _).div hden fun _ hp ↦ hp).smul hgen)
      · exact ((contDiffOn_const.div hden fun _ hp ↦ hp).neg).smul hgen
    · fin_cases idx <;> [exact contDiffOn_negCoord3; exact contDiffOn_const; exact contDiffOn_const]
    · have hne : p.1 3 + p.2 0 ≠ 0 := hp
      change fderiv ℝ academicΨx.uncurry p (v idx p) = w idx (academicΨx p.1 p.2)
      rw [(hasFDerivAt_academicΨx p).fderiv, ← Prod.eta p]
      fin_cases idx
      · simp only [v, w]
        rw [academicΨxDiff_apply]
        ext i; fin_cases i <;> simp [academicΨx]
      · simp only [v, w, Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_zero, zero_sub]
        rw [academicΨxDiff_apply]
        ext i; fin_cases i <;> simp [academicΨx]
        field_simp; simp
      · simp only [v, w, Prod.smul_mk, smul_zero]
        rw [academicΨxDiff_apply]
        ext i; fin_cases i <;> simp [academicΨx]
        field_simp
  · have hne : p.1 3 + p.2 0 ≠ 0 := hp
    refine ⟨?_, le_antisymm ?_ ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro c hc
      have hdv1 := congrFun (congrArg Prod.snd hc) 1; have hdv0 := congrFun (congrArg Prod.snd hc) 0
      have hdz1 := congrFun (congrArg Prod.fst hc) 1
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Prod.snd_add, Prod.fst_add, Pi.add_apply] at hdv1 hdv0 hdz1
      have hc0 : c 0 = 0 := by simpa using hdv1
      have hc1 : c 1 = 0 := by simpa using hdv0
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (by simpa [hc0, hc1] using hdz1)).resolve_right
        (neg_ne_zero.mpr (inv_ne_zero hne))
      intro j; fin_cases j <;> assumption
    · unfold academicAssocE1; rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
      fin_cases idx
      · refine ⟨![0, 0, -(p.1 3 + p.2 0)], ?_⟩
        rw [Fin.sum_univ_three]
        have h2 : -(p.1 3 + p.2 0) • v 2 p =
            ((![0, 1, -p.1 3, 0] : Fin 4 → ℝ), (0 : Fin 2 → ℝ)) := by
          simp only [v, Fin.isValue, Matrix.cons_val]
          rw [smul_smul]
          have h1 : -(p.1 3 + p.2 0) * -(1 / (p.1 3 + p.2 0)) = 1 := by field_simp
          rw [h1, one_smul]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_smul, zero_add, h2]
        rfl
      · refine ⟨![0, 1, -p.1 1], ?_⟩
        rw [Fin.sum_univ_three]
        have h12 : (1 : ℝ) • v 1 p + (-p.1 1) • v 2 p = ((0 : Fin 4 → ℝ), Pi.single 0 1) := by
          simp only [v, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val]
          rw [one_smul, smul_smul, sub_eq_add_neg, ← neg_smul, add_assoc, ← add_smul]
          have hc : -(p.1 1 / (p.1 3 + p.2 0)) + -p.1 1 * -(1 / (p.1 3 + p.2 0)) = 0 := by
            field_simp; ring
          rw [hc, zero_smul, add_zero]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_smul, zero_add, h12]
        rfl
      · refine ⟨![1, 0, 0], ?_⟩
        ext1 <;> ext r <;> fin_cases r <;> simp [v, Fin.sum_univ_three]
    · rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
      unfold academicAssocE1; rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
      let c : Fin 3 → ℝ := match idx with
        | ⟨0, _⟩ => ![0, 0, 1]
        | ⟨1, _⟩ => ![-(p.1 1 / (p.1 3 + p.2 0)), 1, 0]
        | ⟨2, _⟩ => ![-(1 / (p.1 3 + p.2 0)), 0, 0]
      refine ⟨c, ?_⟩
      fin_cases idx <;> (ext1 <;> ext r <;> fin_cases r <;> simp [c, v, Fin.sum_univ_three])

private noncomputable def assocTopVF (idx : Fin 6) (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    (Fin 4 → ℝ) × (Fin 2 → ℝ) :=
  match idx with
  | ⟨0, _⟩ => (Pi.single (0 : Fin 4) 1, 0) + (p.2 1) • (Pi.single (2 : Fin 4) 1, 0)
  | ⟨1, _⟩ => (Pi.single (1 : Fin 4) 1, 0) + (p.2 0) • (Pi.single (2 : Fin 4) 1, 0)
  | ⟨2, _⟩ => (Pi.single (2 : Fin 4) 1, 0)
  | ⟨3, _⟩ => (Pi.single (3 : Fin 4) 1, 0)
  | ⟨4, _⟩ => (0, Pi.single (0 : Fin 2) 1) + (p.1 1) • (Pi.single (2 : Fin 4) 1, 0)
  | ⟨5, _⟩ => (0, Pi.single (1 : Fin 2) 1) + (p.1 0) • (Pi.single (2 : Fin 4) 1, 0)

private noncomputable def assocTopWF (idx : Fin 6) (_z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match idx with
  | ⟨0, _⟩ => Pi.single (3 : Fin 4) 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => Pi.single (2 : Fin 4) 1
  | ⟨3, _⟩ => 0 | ⟨4, _⟩ => Pi.single (0 : Fin 4) 1 | ⟨5, _⟩ => Pi.single (1 : Fin 4) 1

private theorem projectable_assocTopVF (idx : Fin 6) :
    ProjectableVectorFieldOn academicAssocRegSet Set.univ academicΨx (assocTopVF idx) := by
  rw [projectableVectorFieldOn_iff]
  refine ⟨?_, assocTopWF idx, by fin_cases idx <;> exact contDiffOn_const, fun p _ ↦ ⟨trivial, ?_⟩⟩
  · fin_cases idx <;> first | exact contDiffOn_const |
      exact contDiffOn_const.add ((contDiffOn_projU _ _).smul contDiffOn_const) |
      exact contDiffOn_const.add ((contDiffOn_projX _ _).smul contDiffOn_const)
  · rw [(hasFDerivAt_academicΨx p).fderiv, academicΨxDiff_apply]
    fin_cases idx <;> (ext i; fin_cases i <;> simp [assocTopVF, assocTopWF])

private theorem linearIndependent_assocTopVF (p : (Fin 4 → ℝ) × (Fin 2 → ℝ)) :
    LinearIndependent ℝ (fun idx : Fin 6 ↦ assocTopVF idx p) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 := congrFun (congrArg Prod.fst hc) 0; have h1 := congrFun (congrArg Prod.fst hc) 1
  have h2 := congrFun (congrArg Prod.fst hc) 2; have h3 := congrFun (congrArg Prod.fst hc) 3
  have h4 := congrFun (congrArg Prod.snd hc) 0; have h5 := congrFun (congrArg Prod.snd hc) 1
  simp only [Fin.sum_univ_six, assocTopVF, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    at h0 h1 h2 h3 h4 h5
  have hc0 : c 0 = 0 := by simpa using h0
  have hc1 : c 1 = 0 := by simpa using h1
  have hc3 : c 3 = 0 := by simpa using h3
  have hc4 : c 4 = 0 := by simpa using h4
  have hc5 : c 5 = 0 := by simpa using h5
  have hc2 : c 2 = 0 := by simpa [hc0, hc1, hc3, hc4, hc5] using h2
  intro j; fin_cases j <;> assumption

private theorem projDist_assocE2 :
    ProjectableDistributionOn academicAssocRegSet Set.univ academicΨx
      (fun _ ↦ academicAssocE2) 5 := by
  let ι : Fin 5 → Fin 6 := ![0, 1, 2, 4, 5]
  rw [projectableDistributionOn_iff]
  refine ⟨isOpen_academicAssocRegSet, isOpen_univ, fun j ↦ assocTopVF (ι j),
    fun j ↦ projectable_assocTopVF (ι j),
      fun p _ ↦ ⟨(linearIndependent_assocTopVF p).comp ι (by decide), ?_⟩⟩
  refine le_antisymm ?_ ?_
  · unfold academicAssocE2; rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    let c : Fin 5 → ℝ := match idx with
      | ⟨0, _⟩ => ![1, 0, -p.2 1, 0, 0]
      | ⟨1, _⟩ => ![0, 1, -p.2 0, 0, 0]
      | ⟨2, _⟩ => ![0, 0, 1, 0, 0]
      | ⟨3, _⟩ => ![0, 0, -p.1 1, 1, 0]
      | ⟨4, _⟩ => ![0, 0, -p.1 0, 0, 1]
    refine ⟨c, ?_⟩
    fin_cases idx <;> (ext1 <;> ext r <;> fin_cases r <;> simp [c, ι, assocTopVF,
      Fin.sum_univ_five])
  · rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
    unfold academicAssocE2; rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    let c : Fin 5 → ℝ := match idx with
      | ⟨0, _⟩ => ![1, 0, p.2 1, 0, 0]
      | ⟨1, _⟩ => ![0, 1, p.2 0, 0, 0]
      | ⟨2, _⟩ => ![0, 0, 1, 0, 0]
      | ⟨3, _⟩ => ![0, 0, p.1 1, 1, 0]
      | ⟨4, _⟩ => ![0, 0, p.1 0, 0, 1]
    refine ⟨c, ?_⟩
    fin_cases idx <;> (ext1 <;> ext r <;> fin_cases r <;> simp [c, ι, assocTopVF,
      Fin.sum_univ_five])

private theorem projDist_assocTop :
    ProjectableDistributionOn academicAssocRegSet Set.univ academicΨx
      (fun _ ↦ (⊤ : Submodule ℝ ((Fin 4 → ℝ) × (Fin 2 → ℝ)))) 6 := by
  rw [projectableDistributionOn_iff]
  refine ⟨isOpen_academicAssocRegSet, isOpen_univ, assocTopVF, projectable_assocTopVF,
    fun p _ ↦ ⟨linearIndependent_assocTopVF p, le_antisymm ?_ le_top⟩⟩
  rintro ⟨dz, dv⟩ _; rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![dz 0, dz 1, dz 2 - p.2 1 * dz 0 - p.2 0 * dz 1 - p.1 1 * dv 0 - p.1 0 * dv 1,
    dz 3, dv 0, dv 1], ?_⟩
  ext1 <;> ext r <;> fin_cases r <;> simp [assocTopVF, Fin.sum_univ_six]; ring

/-- Verification of Algorithm 1 on
`academicAssocRegSet × Set.univ` for the associated system. -/
theorem academicAssocSeq_valid :
    AlgorithmSequenceOn academicAssocRegSet Set.univ
      academicExtendedPlant.associated.f academicAssocSeq := by
  rw [associated_f, algorithmSequenceOn_iff]
  refine ⟨isOpen_academicAssocRegSet, isOpen_univ, fun _ _ ↦ ⟨trivial, trivial⟩, rfl,
    fun _ _ ↦ rfl, fun k ↦ ?_⟩
  have hsmoothTop : IsSmoothDistributionOn Set.univ (fun _ ↦ (⊤ : Submodule ℝ (Fin 4 → ℝ))) 4 := by
    rw [isSmoothDistributionOn_iff]
    refine ⟨isOpen_univ, fun idx _ ↦ Pi.single idx 1, fun _ ↦ contDiffOn_const, fun _ _ ↦ ?_⟩
    refine ⟨Pi.linearIndependent_single_one (Fin 4) ℝ, le_antisymm (fun x _ ↦ ?_) le_top⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨x, by ext i; simp [Finset.sum_apply, Pi.single_apply]⟩
  have hmapE2 : ∀ p, (⊤ : Submodule ℝ (Fin 4 → ℝ)) =
      Submodule.map (fderiv ℝ academicΨx.uncurry p : _ →ₗ[ℝ] _) academicAssocE2 := fun p ↦ by
    refine le_antisymm (fun z' _ ↦ Submodule.mem_map.mpr
      ⟨(![z' 3, 0, z' 2 + p.2 1 * z' 3 + p.1 1 * z' 0 +
        p.1 0 * z' 1, 0], ![z' 0, z' 1]), ?_, ?_⟩) le_top
    · rw [academicAssocE2, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![z' 3, 0, z' 2 + p.2 1 * z' 3 + p.1 1 * z' 0 + p.1 0 * z' 1, z' 0, z' 1], ?_⟩
      ext1 <;> ext i <;> fin_cases i <;> simp [Fin.sum_univ_five]
    · change fderiv ℝ academicΨx.uncurry p _ = z'
      rw [(hasFDerivAt_academicΨx p).fderiv,
        academicΨxDiff_apply]; ext i; fin_cases i <;> simp; ring
  have hdψ_v1 : ∀ p : (Fin 4 → ℝ) × (Fin 2 → ℝ),
      fderiv ℝ academicΨx.uncurry p ((0 : Fin 4 → ℝ), Pi.single 1 1) =
        ![0, 1, -(academicΨx p.1 p.2) 3, 0] := fun p ↦ by
    rw [(hasFDerivAt_academicΨx p).fderiv, academicΨxDiff_apply]
    ext i; fin_cases i <;> simp [academicΨx]
  rcases k with _ | _ | _ | k
  · rw [isLargestProjectableSubdistOn_iff, isSmoothDistributionOn_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, rfl, ?_⟩
    · rw [projectableDistributionOn_iff]
      refine ⟨isOpen_academicAssocRegSet, isOpen_univ,
        fun _ _ ↦ ((0 : Fin 4 → ℝ), Pi.single 1 1), fun _ ↦ ?_, fun _ _ ↦ ?_⟩
      · rw [projectableVectorFieldOn_iff]
        exact ⟨contDiffOn_const, fun z ↦ ![0, 1, -z 3, 0], contDiffOn_negCoord3,
          fun p _ ↦ ⟨trivial, hdψ_v1 p⟩⟩
      · refine ⟨?_, by simp [academicAssocSeq, academicAssocD0]⟩
        dsimp only [academicAssocSeq]; rw [Fintype.linearIndependent_iff]; intro c hc i
        exact Subsingleton.elim i 0 ▸ (by simpa using congrFun (congrArg Prod.snd hc) 1 : c 0 = 0)
    · intro p _
      dsimp only [academicAssocSeq, academicAssocD0, academicOrigE0]
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
    · intro U' _ D' d' _ hU' _ _ hD' hD'E p₀ hp₀
      rw [projectableDistributionOn_iff] at hD'
      obtain ⟨_, _, v', hv'_proj, hv'_span⟩ := hD'
      rw [(hv'_span p₀ hp₀).2, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have hv'_i := hv'_proj i
      rw [projectableVectorFieldOn_iff] at hv'_i
      obtain ⟨_, w, _, hw⟩ := hv'_i
      have hv_prop : ∀ p ∈ U',
          (v' i p).1 = 0 ∧ fderiv ℝ academicΨx.uncurry p (v' i p) = w (academicΨx p.1 p.2) := by
        intro p hp
        have hmem := hD'E p hp ((hv'_span p hp).2 ▸ Submodule.subset_span (Set.mem_range_self i))
        change v' i p ∈ academicOrigE0 at hmem
        rw [academicOrigE0, Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem; exact ⟨by simp [← hc], (hw p hp).2⟩
      have hrel : ∀ p ∈ U',
          -p.1 1 * (w (academicΨx p.1 p.2)) 0 - p.1 0 * (w (academicΨx p.1 p.2)) 1 =
            (w (academicΨx p.1 p.2)) 2 := fun p hp ↦ by
        obtain ⟨hdz, hfp⟩ := hv_prop p hp
        rw [(hasFDerivAt_academicΨx p).fderiv, academicΨxDiff_apply] at hfp
        have hc0 := congrFun hfp 0; have hc1 := congrFun hfp 1; have hc2 := congrFun hfp 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hdz,
          Pi.zero_apply, mul_zero, sub_zero, Fin.isValue] at hc0 hc1 hc2
        rw [← hc0, ← hc1, ← hc2]; ring
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU' p₀ hp₀
      have hw0_eq : (w (academicΨx p₀.1 p₀.2)) 0 = 0 := by
        let r : ℝ := δ / (2 * (1 + |p₀.2 0|))
        have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
        let z' : Fin 4 → ℝ := p₀.1 + r • Pi.single 1 1 + (r * p₀.2 0) • Pi.single 2 1
        have hz'_mem : (z', p₀.2) ∈ U' := by
          have hsub : p₀.1 + (δ / (2 * (1 + |-p₀.2 0|))) • Pi.single 1 1 -
              ((δ / (2 * (1 + |-p₀.2 0|))) * (-p₀.2 0)) • Pi.single 2 1 = z' := by
            simp [z', r, abs_neg, sub_eq_add_neg]
          rw [← hsub]; exact mem_ball_perturb_state hδ_pos hball 1 (by decide)
        have hψ_eq : academicΨx z' p₀.2 = academicΨx p₀.1 p₀.2 := by
          ext idx; fin_cases idx <;> simp [academicΨx, z']; ring
        have h1 := hrel p₀ hp₀; have h2 :=
          hrel (z', p₀.2) hz'_mem; rw [hψ_eq] at h2; dsimp only at h2
        have hz'0 : z' 0 = p₀.1 0 := by simp [z']
        have hz'1 : z' 1 = p₀.1 1 + r := by simp [z']
        rw [hz'0, hz'1] at h2
        exact (mul_eq_zero.mp (by linarith : r * _ = 0)).resolve_left hr_pos.ne'
      obtain ⟨hdz0, hfp0⟩ := hv_prop p₀ hp₀
      rw [(hasFDerivAt_academicΨx p₀).fderiv, academicΨxDiff_apply] at hfp0
      have hdv0 : (v' i p₀).2 0 = 0 := by
        have h0 := congrFun hfp0 0
        simp only [Matrix.cons_val_zero] at h0
        exact h0.trans hw0_eq
      have hvec : v' i p₀ = (v' i p₀).2 1 • ((0 : Fin 4 → ℝ), Pi.single 1 1) := by
        ext1 <;> [simp [hdz0]; (ext j; fin_cases j <;> simp [hdv0])]
      change v' i p₀ ∈ academicAssocD0; rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · refine ⟨isOpen_univ, fun _ z ↦ ![0, 1, -z 3, 0], fun _ ↦ contDiffOn_negCoord3, fun z _ ↦ ?_⟩
      refine ⟨?_, by simp [academicAssocSeq, academicAssocΔ1]⟩
      dsimp only [academicAssocSeq]; rw [Fintype.linearIndependent_iff]; intro c hc i
      exact Subsingleton.elim i 0 ▸ (by simpa using congrFun hc 1 : c 0 = 0)
    · intro p _
      change academicAssocΔ1 (academicΨx p.1 p.2) =
        Submodule.map (fderiv ℝ academicΨx.uncurry p : _ →ₗ[ℝ] _) academicAssocD0
      rw [academicAssocΔ1, academicAssocD0, Submodule.map_span, Set.image_singleton]
      congr 2; exact (hdψ_v1 p).symm
    · intro p _
      change academicAssocE1 p.1 =
        Submodule.comap (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 2 → ℝ) : _ →ₗ[ℝ] _)
          (academicAssocΔ1 p.1)
      refine le_antisymm (by
        rw [academicAssocE1, Submodule.span_le]; rintro _ ⟨idx, rfl⟩
        fin_cases idx <;> simp [academicAssocΔ1]) ?_
      rintro ⟨dz, dv⟩ hmem
      simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_fst'] at hmem
      rw [academicAssocΔ1, Submodule.mem_span_singleton] at hmem; obtain ⟨c, hc⟩ := hmem
      rw [academicAssocE1, Submodule.mem_span_range_iff_exists_fun]; refine ⟨![c, dv 0, dv 1], ?_⟩
      ext1 <;> [ext i; ext j] <;> [fin_cases i; fin_cases j] <;> simp [Fin.sum_univ_three, ← hc]
  · rw [isLargestProjectableSubdistOn_iff, isSmoothDistributionOn_iff]
    refine ⟨⟨projDist_assocE1, fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ _ hsub p hp ↦ hsub p hp⟩,
      ?_, ?_, rfl, ?_⟩
    · refine ⟨isOpen_univ, fun idx _ ↦ Pi.single idx.castSucc 1, fun _ ↦ contDiffOn_const,
      fun _ _ ↦ ⟨?_, ?_⟩⟩
      · dsimp only [academicAssocSeq]; rw [Fintype.linearIndependent_iff]; intro c hc j
        have hcj := congrFun hc j.castSucc
        rw [Finset.sum_apply] at hcj
        simpa [Pi.single_apply, Fin.castSucc_inj] using hcj
      · have hrange : (fun i : Fin 3 ↦ Pi.single (i.castSucc : Fin 4) (1 : ℝ)) =
            ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] := by ext i; fin_cases i <;> rfl
        simp [academicAssocSeq, academicAssocΔ2, hrange]
    · intro p hp
      have hne : p.1 3 + p.2 0 ≠ 0 := hp
      change academicAssocΔ2 =
        Submodule.map (fderiv ℝ academicΨx.uncurry p : _ →ₗ[ℝ] _) (academicAssocE1 p.1)
      apply le_antisymm
      · rw [academicAssocΔ2, Submodule.span_le]; rintro _ ⟨idx, rfl⟩; rw [SetLike.mem_coe,
        Submodule.mem_map]
        let v0 : (Fin 4 → ℝ) × (Fin 2 → ℝ) := (![0, 1, -p.1 3, 0], 0)
        have hv0 : v0 ∈ academicAssocE1 p.1 := Submodule.subset_span ⟨0, rfl⟩
        fin_cases idx
        · refine ⟨(0, Pi.single 0 1) - (p.1 1 / (p.1 3 + p.2 0)) • v0,
            Submodule.sub_mem _ (Submodule.subset_span ⟨1, rfl⟩) (Submodule.smul_mem _ _ hv0), ?_⟩
          change fderiv ℝ academicΨx.uncurry p _ = Pi.single 0 1
          rw [map_sub, map_smul, (hasFDerivAt_academicΨx p).fderiv, ← Prod.eta p]
          dsimp only [v0]
          rw [academicΨxDiff_apply, academicΨxDiff_apply]
          ext i; fin_cases i <;> simp
          field_simp
          have hz : -(p.1 3 + p.2 0) - (-p.1 3 - p.2 0) = 0 := by linarith
          rw [hz]; simp
        · refine ⟨(0, Pi.single 1 1) - (p.1 0 / (p.1 3 + p.2 0)) • v0,
            Submodule.sub_mem _ (Submodule.subset_span ⟨2, rfl⟩) (Submodule.smul_mem _ _ hv0), ?_⟩
          change fderiv ℝ academicΨx.uncurry p _ = Pi.single 1 1
          rw [map_sub, map_smul, (hasFDerivAt_academicΨx p).fderiv, ← Prod.eta p]
          dsimp only [v0]
          rw [academicΨxDiff_apply, academicΨxDiff_apply]
          ext i; fin_cases i <;> simp
          field_simp
          have hz : -(p.1 3 + p.2 0) - (-p.1 3 - p.2 0) = 0 := by linarith
          rw [hz]; simp
        · refine ⟨(-(1 / (p.1 3 + p.2 0))) • v0, Submodule.smul_mem _ _ hv0, ?_⟩
          change fderiv ℝ academicΨx.uncurry p _ = Pi.single 2 1
          rw [map_smul, (hasFDerivAt_academicΨx p).fderiv, ← Prod.eta p]
          dsimp only [v0]
          rw [academicΨxDiff_apply]
          ext i; fin_cases i <;> simp
          field_simp
          linarith
      · rw [academicAssocE1, Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
        rw [academicAssocΔ2, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
        fin_cases idx
        · refine ⟨![0, 0, -(p.1 3 + p.2 0)], ?_⟩
          rw [(hasFDerivAt_academicΨx p).fderiv]
          change _ = academicΨxDiff (p.1, p.2) (![0, 1, -p.1 3, 0], 0)
          rw [academicΨxDiff_apply]; ext i; fin_cases i <;> simp [Fin.sum_univ_three]; ring
        · refine ⟨![1, 0, -p.1 1], ?_⟩
          rw [(hasFDerivAt_academicΨx p).fderiv]
          change _ = academicΨxDiff (p.1, p.2) (0, Pi.single 0 1)
          rw [academicΨxDiff_apply p.1 p.2 0 (Pi.single 0 1)]
          ext i; fin_cases i <;> simp [Fin.sum_univ_three]
        · refine ⟨![0, 1, -p.1 0], ?_⟩
          rw [(hasFDerivAt_academicΨx p).fderiv]
          change _ = academicΨxDiff (p.1, p.2) (0, Pi.single 1 1)
          rw [academicΨxDiff_apply p.1 p.2 0 (Pi.single 1 1)]
          ext i; fin_cases i <;> simp [Fin.sum_univ_three]
    · intro p _
      change academicAssocE2 =
        Submodule.comap (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 2 → ℝ) : _ →ₗ[ℝ] _)
          academicAssocΔ2
      refine le_antisymm (by
        rw [academicAssocE2, Submodule.span_le]; rintro _ ⟨idx, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        fin_cases idx <;> simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_fst']
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
        · exact Submodule.zero_mem _
        · exact Submodule.zero_mem _) ?_
      rintro ⟨dz, dv⟩ hmem
      simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_fst'] at hmem
      rw [academicAssocΔ2, Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
      rw [academicAssocE2, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![c 0, c 1, c 2, dv 0, dv 1], ?_⟩
      ext1 <;> [rw [← hc]; skip] <;> [ext i; ext j] <;> [fin_cases i; fin_cases j] <;>
        simp [Fin.sum_univ_five, Fin.sum_univ_three, Finset.sum_apply]
  · rw [isLargestProjectableSubdistOn_iff]
    refine ⟨⟨projDist_assocE2, fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ _ hsub p hp ↦ hsub p hp⟩,
      hsmoothTop, fun p _ ↦ hmapE2 p, rfl, fun _ _ ↦ by simp [academicAssocSeq]⟩
  · rw [isLargestProjectableSubdistOn_iff]
    refine ⟨⟨projDist_assocTop, fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ _ hsub p hp ↦ hsub p hp⟩,
      hsmoothTop, fun p _ ↦ ?_, rfl, fun _ _ ↦ by simp [academicAssocSeq]⟩
    dsimp only [academicAssocSeq]
    exact le_antisymm (by rw [hmapE2 p]; exact Submodule.map_mono le_top) le_top

end DistributionSequences

/-- By the necessity direction of Theorem 1 (`dimE_eq_of_isForwardFlatAt`) applied to
`academicOrigSeq_valid` and `academicOrigSeq_not_forward_flat`, the original system
`academicExtendedPlant` is not forward-flat around any equilibrium
`(academicEqState c d, academicEqInput c)` (proved strictly under standard Lean axioms). -/
theorem academicExtendedPlant_not_isForwardFlatAt (c d : ℝ) :
    ¬ IsForwardFlatAt academicExtendedPlant (academicEqState c d) (academicEqInput c) := by
  have hVf : ∀ z ∈ (Set.univ : Set (Fin 4 → ℝ)),
      ∃ p ∈ (Set.univ : Set ((Fin 4 → ℝ) × (Fin 2 → ℝ))), academicExtendedPlant.f p.1 p.2 = z := by
    intro z _
    refine ⟨(![0, 0, z 2, z 0], ![z 3, z 1]), trivial, ?_⟩
    ext i; fin_cases i <;> simp [academicExtendedPlant, academicPlant, academicF]
  intro hfwd
  exact academicOrigSeq_not_forward_flat 1
    (dimE_eq_of_isForwardFlatAt academicExtendedPlant
      (academicEqState c d) (academicEqInput c) (academicPlant_isEquilibrium c d)
      (fun _ _ ↦ trivial) trivial hVf academicOrigSeq academicOrigSeq_valid
      (kbar := 2) (by decide) rfl hfwd)

/-- Constant-rank regularity of `ker(d(academicExtendedPlant.associated.f)_p) ⊓ E_k(p)` on the
regular locus `academicAssocRegSet = { (z, v) | z^4 + v^1 ≠ 0 }` for `k < 4`, with constant ranks
`0, 0, 1, 2` for `k = 0, 1, 2, 3`. -/
theorem academicAssocSeq_ker_const_rank :
    ∀ k < 4, ∃ d : ℕ, ∀ p ∈ academicAssocRegSet,
      Module.finrank ℝ
        ↥(LinearMap.ker (fderiv ℝ academicExtendedPlant.associated.f.uncurry p :
          ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 4 → ℝ)) ⊓ academicAssocSeq.E k p) = d := by
  have hker_mem : ∀ (p w : (Fin 4 → ℝ) × (Fin 2 → ℝ)),
      w ∈ LinearMap.ker (fderiv ℝ academicExtendedPlant.associated.f.uncurry p :
        ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 4 → ℝ)) ↔
        w.2 0 = 0 ∧ w.2 1 = 0 ∧ w.1 0 = 0 ∧ w.1 2 = p.2 0 * w.1 1 := by
    rintro ⟨z, v⟩ ⟨dz, dv⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, associated_f, academicExtendedPlant_ψx_def,
      (hasFDerivAt_academicΨx (z, v)).fderiv, academicΨxDiff_apply]
    constructor
    · intro h
      have h0 : dv 0 = 0 := by simpa using congrFun h 0
      have h1 : dv 1 = 0 := by simpa using congrFun h 1
      have h2 := congrFun h 2
      have h3 : dz 0 = 0 := by simpa using congrFun h 3
      simp only [Matrix.cons_val_two, Pi.zero_apply, h0, h1, h3, mul_zero, sub_zero] at h2
      exact ⟨h0, h1, h3, sub_eq_zero.mp h2⟩
    · rintro ⟨h0, h1, h3, h2⟩
      dsimp only at h0 h1 h3 h2
      ext i; fin_cases i
      · simp [h0]
      · simp [h1]
      · simp [h0, h1, h3, h2]
      · simp [h3]
  intro k hk
  interval_cases k
  · refine ⟨0, fun p _ ↦ ?_⟩
    have hbot : LinearMap.ker (fderiv ℝ academicExtendedPlant.associated.f.uncurry p :
        ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 4 → ℝ)) ⊓ academicAssocSeq.E 0 p = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro w ⟨hwk, hwE⟩
      obtain ⟨h0, h1, _, _⟩ := (hker_mem p w).mp hwk
      change w ∈ academicOrigE0 at hwE
      rw [academicOrigE0, Submodule.mem_span_range_iff_exists_fun] at hwE
      obtain ⟨c, rfl⟩ := hwE
      have hc0 : c 0 = 0 := by simpa [Fin.sum_univ_two] using h0
      have hc1 : c 1 = 0 := by simpa [Fin.sum_univ_two] using h1
      simp [Fin.sum_univ_two, hc0, hc1]
    rw [hbot, finrank_bot]
  · refine ⟨0, fun p hp ↦ ?_⟩
    have hne : p.1 3 + p.2 0 ≠ 0 := hp
    have hbot : LinearMap.ker (fderiv ℝ academicExtendedPlant.associated.f.uncurry p :
        ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 4 → ℝ)) ⊓ academicAssocSeq.E 1 p = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro w ⟨hwk, hwE⟩
      obtain ⟨h0, h1, _, h2⟩ := (hker_mem p w).mp hwk
      change w ∈ academicAssocE1 p.1 at hwE
      rw [academicAssocE1, Submodule.mem_span_range_iff_exists_fun] at hwE
      obtain ⟨c, rfl⟩ := hwE
      have hc1 : c 1 = 0 := by simpa [Fin.sum_univ_three] using h0
      have hc2 : c 2 = 0 := by simpa [Fin.sum_univ_three] using h1
      have h2' : c 0 * (-p.1 3) = p.2 0 * c 0 := by simpa [Fin.sum_univ_three] using h2
      have hc0 : c 0 = 0 :=
        (mul_eq_zero.mp (by linarith : c 0 * (p.1 3 + p.2 0) = 0)).resolve_right hne
      ext1 <;> [ext i; ext j] <;> [fin_cases i; fin_cases j] <;>
        simp [Fin.sum_univ_three, hc0, hc1, hc2]
    rw [hbot, finrank_bot]
  · refine ⟨1, fun p _ ↦ ?_⟩
    let b : (Fin 4 → ℝ) × (Fin 2 → ℝ) := (![0, 1, p.2 0, 0], 0)
    have heq : LinearMap.ker (fderiv ℝ academicExtendedPlant.associated.f.uncurry p :
        ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 4 → ℝ)) ⊓ academicAssocSeq.E 2 p =
        Submodule.span ℝ {b} := by
      apply le_antisymm
      · rintro w ⟨hwk, hwE⟩
        obtain ⟨h0, h1, h3, h2⟩ := (hker_mem p w).mp hwk
        change w ∈ academicAssocE2 at hwE
        rw [academicAssocE2, Submodule.mem_span_range_iff_exists_fun] at hwE
        obtain ⟨c, hc⟩ := hwE
        have hw3 : w.1 3 = 0 := by
          have := congrFun (congrArg Prod.fst hc) 3
          simpa [Fin.sum_univ_five] using this.symm
        rw [Submodule.mem_span_singleton]
        refine ⟨w.1 1, ?_⟩
        ext1 <;> [ext i; ext j] <;> [fin_cases i; fin_cases j] <;>
          simp [b, h0, h1, h3, h2, hw3, mul_comm]
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨(hker_mem p b).mpr (by simp [b]), ?_⟩
        change b ∈ academicAssocE2
        rw [academicAssocE2, Submodule.mem_span_range_iff_exists_fun]
        refine ⟨![0, 1, p.2 0, 0, 0], ?_⟩
        ext1 <;> [ext i; ext j] <;> [fin_cases i; fin_cases j] <;> simp [b, Fin.sum_univ_five]
    rw [heq, finrank_span_singleton]
    intro hb
    have h1 := congrFun (congrArg Prod.fst hb) 1
    simp [b] at h1
  · refine ⟨2, fun p _ ↦ ?_⟩
    let b : Fin 2 → (Fin 4 → ℝ) × (Fin 2 → ℝ) :=
      ![(![0, 1, p.2 0, 0], 0), (![0, 0, 0, 1], 0)]
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h1 : c 0 = 0 := by simpa [b, Fin.sum_univ_two] using congrFun (congrArg Prod.fst hc) 1
      have h3 : c 1 = 0 := by simpa [b, Fin.sum_univ_two] using congrFun (congrArg Prod.fst hc) 3
      intro i; fin_cases i <;> assumption
    have heq : LinearMap.ker (fderiv ℝ academicExtendedPlant.associated.f.uncurry p :
        ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 4 → ℝ)) ⊓ academicAssocSeq.E 3 p =
        Submodule.span ℝ (Set.range b) := by
      change LinearMap.ker _ ⊓ ⊤ = _
      rw [inf_top_eq]
      apply le_antisymm
      · intro w hwk
        obtain ⟨h0, h1, h3, h2⟩ := (hker_mem p w).mp hwk
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨![w.1 1, w.1 3], ?_⟩
        ext1 <;> [ext i; ext j] <;> [fin_cases i; fin_cases j] <;>
          simp [b, Fin.sum_univ_two, h0, h1, h3, h2, mul_comm]
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, hker_mem]
        fin_cases i <;> simp [b]
    rw [heq, finrank_span_eq_card hli, Fintype.card_fin]

/-- Surjectivity of `academicExtendedPlant.associated.f` onto `Set.univ` restricted to the
regular locus `academicAssocRegSet = { (z, v) | z^4 + v^1 ≠ 0 }`. -/
theorem academicAssocSeq_surj_regSet :
    ∀ z' : Fin 4 → ℝ,
      ∃ p ∈ academicAssocRegSet, academicExtendedPlant.associated.f p.1 p.2 = z' := by
  intro z'
  refine ⟨(![z' 3, 0, z' 2 + z' 3 * z' 1, 1 - z' 0], ![z' 0, z' 1]), ?_, ?_⟩
  · change (1 - z' 0) + z' 0 ≠ 0
    simp
  · ext i; fin_cases i <;> simp [academicExtendedPlant, academicΨx]

/-- Combined Algorithm 1 witness for `academicExtendedPlant.associated` at any regular equilibrium
`(academicEqState c d, academicEqInput c)` with `c ≠ 0`, showing equilibrium membership, membership
of `(f(x₀, u₀), g(x₀, u₀))` in `academicAssocRegSet`, validity of `academicAssocSeq`, and
termination at `kbar = 4` with `dim(E_4) = dim(E_3) = 4 + 2`. -/
theorem academicExtendedPlant_assoc_algorithm_witness {c d : ℝ} (hc : c ≠ 0) :
    IsEquilibrium academicExtendedPlant.toDiscretePlant (academicEqState c d) (academicEqInput c) ∧
      (academicExtendedPlant.f (academicEqState c d) (academicEqInput c),
        academicExtendedPlant.g (academicEqState c d) (academicEqInput c)) ∈ academicAssocRegSet ∧
      AlgorithmSequenceOn academicAssocRegSet Set.univ
        academicExtendedPlant.associated.f academicAssocSeq ∧
      academicAssocSeq.dimE 4 = academicAssocSeq.dimE 3 ∧
      academicAssocSeq.dimE 3 = 4 + 2 := by
  refine ⟨academicPlant_isEquilibrium c d, ?_, academicAssocSeq_valid, rfl, rfl⟩
  have hmem : academicExtendedPlant.f (academicEqState c d) (academicEqInput c) 3 +
      academicExtendedPlant.g (academicEqState c d) (academicEqInput c) 0 = c + c := by
    simp [academicExtendedPlant, academicPlant, academicF, academicG,
      academicEqState, academicEqInput]
  change _ ≠ 0
  rw [hmem]
  exact fun h ↦ hc (by linarith)

end Papers.arxiv_2602_08385
