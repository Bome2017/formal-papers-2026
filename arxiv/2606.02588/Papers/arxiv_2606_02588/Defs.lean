module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, Byung-Hak Hwang, Hyojae Lim,
   Jihoon Hyun, Ilkyoo Choi, Yeachan Park, Jineon Baek, Hyukpyo Hong, Keewoo Lee, Jaeseong Heo,
   Hyungryul Baik, Chul-hee Lee, Kyu-Hwan Lee, "Lean-GAP: A Dataset of Formalized Graduate
   Algebra Problems", arXiv:2606.02588, https://arxiv.org/abs/2606.02588. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# Lean-GAP Definitions and Group Presentations

Shared definitions, group presentations, and explicit answer tables for the graduate algebra
exercises presented in Lee et al., *"Lean-GAP: A Dataset of Formalized Graduate Algebra Problems"*
(`arXiv:2606.02588`).

## Main definitions

- `df1111Ans`: Explicit additive order of each element of `ZMod 12` (§5.1.2, `main.tex:751-757`).
- `F20Gen`, `F₂₀`: Presentation of the Frobenius group of order 20 (§5.1.3, `main.tex:770-779`).
- `df3216Lagrange`: Universe-polymorphic statement of Lagrange's theorem (Appendix A.4,
  `main.tex:1079-1080`).
- `MGen`, `M`: Presentation of the modular group of order 16 (Appendix A.4, `main.tex:1102-1111`).
- `QDGen`, `QD`, `df2511Ans`, `df2511Groups`, `qdG₀`–`qdH₃`: Presentation of the quasidihedral
  group of order 16 and its subgroup lattice vertices (Appendix A.4 & Figure 2,
  `main.tex:1177-1216`).
-/

namespace Papers.arxiv_2606_02588

public section

/-- Explicit additive orders of elements in `ℤ / 12ℤ` for Dummit–Foote Exercise 1.1.11
(§5.1.2, `main.tex:751-757`). -/
@[expose] def df1111Ans : Fin 12 → ℕ
  | 0 => 1
  | 1 => 12
  | 2 => 6
  | 3 => 4
  | 4 => 3
  | 5 => 12
  | 6 => 2
  | 7 => 12
  | 8 => 3
  | 9 => 4
  | 10 => 6
  | 11 => 12

/-- Generators for the presentation of the Frobenius group `F₂₀` (§5.1.3, `main.tex:770`). -/
inductive F20Gen
  | u
  | v
  deriving DecidableEq, Repr

/-- Defining relators for the Frobenius group `F₂₀ = ⟨u, v | u⁴ = v⁵ = 1, u v u⁻¹ v⁻² = 1⟩`
(§5.1.3, `main.tex:773-777`). -/
@[expose] def f20Rels : Set (FreeGroup F20Gen) :=
  { (FreeGroup.of F20Gen.u) ^ (4 : ℕ),
    (FreeGroup.of F20Gen.v) ^ (5 : ℕ),
    (FreeGroup.of F20Gen.u) * (FreeGroup.of F20Gen.v) *
      (FreeGroup.of F20Gen.u) ^ (-1 : ℤ) * (FreeGroup.of F20Gen.v) ^ (-2 : ℤ) }

/-- The Frobenius group `F₂₀` of order 20 defined by generators and relations
(§5.1.3, `main.tex:773-779`). -/
abbrev F₂₀ : Type := PresentedGroup f20Rels

namespace F₂₀

/-- Canonical generator image from `F20Gen` into `F₂₀`. -/
abbrev of (x : F20Gen) : F₂₀ := PresentedGroup.of x

/-- First generator `u` of `F₂₀` (of order 4). -/
abbrev u : F₂₀ := PresentedGroup.of F20Gen.u

/-- Second generator `v` of `F₂₀` (of order 5). -/
abbrev v : F₂₀ := PresentedGroup.of F20Gen.v

/-- The defining relation `u ^ 4 = 1` in `F₂₀`. -/
theorem u_pow_four : u ^ 4 = 1 := by
  have h : PresentedGroup.mk f20Rels ((FreeGroup.of F20Gen.u) ^ (4 : ℕ)) = 1 :=
    PresentedGroup.one_of_mem (by simp [f20Rels])
  simpa [u, PresentedGroup.of] using h

/-- The defining relation `v ^ 5 = 1` in `F₂₀`. -/
theorem v_pow_five : v ^ 5 = 1 := by
  have h : PresentedGroup.mk f20Rels ((FreeGroup.of F20Gen.v) ^ (5 : ℕ)) = 1 :=
    PresentedGroup.one_of_mem (by simp [f20Rels])
  simpa [v, PresentedGroup.of] using h

/-- The defining conjugation relation `u * v = v ^ 2 * u` in `F₂₀`. -/
theorem u_mul_v : u * v = v ^ 2 * u := by
  have h : PresentedGroup.mk f20Rels
      ((FreeGroup.of F20Gen.u) * (FreeGroup.of F20Gen.v) *
        (FreeGroup.of F20Gen.u) ^ (-1 : ℤ) * (FreeGroup.of F20Gen.v) ^ (-2 : ℤ)) = 1 :=
    PresentedGroup.one_of_mem (by simp [f20Rels])
  have h' : u * v * u⁻¹ * (v ^ 2)⁻¹ = 1 := by
    simpa [u, v, PresentedGroup.of, zpow_neg, zpow_one, zpow_ofNat] using h
  calc
    u * v = (u * v * u⁻¹ * (v ^ 2)⁻¹) * v ^ 2 * u := by group
    _ = 1 * v ^ 2 * u := by rw [h']
    _ = v ^ 2 * u := by group

/-- Universal property of `F₂₀` constructing a homomorphism from generator images satisfying
the three defining relations. -/
def toGroup {G : Type*} [Group G] (gu gv : G) (hu : gu ^ 4 = 1) (hv : gv ^ 5 = 1)
    (hrel : gu * gv = gv ^ 2 * gu) : F₂₀ →* G :=
  PresentedGroup.toGroup (f := fun | .u => gu | .v => gv) <| by
    intro r hr
    rcases hr with rfl | rfl | rfl
    · simp [hu]
    · simp [hv]
    · have h' : gu * gv * gu⁻¹ * (gv ^ 2)⁻¹ = 1 := by
        calc
          gu * gv * gu⁻¹ * (gv ^ 2)⁻¹ = (gv ^ 2 * gu) * gu⁻¹ * (gv ^ 2)⁻¹ := by rw [hrel]
          _ = 1 := by group
      simpa [zpow_neg, zpow_one, zpow_ofNat] using h'

/-- Evaluation of `F₂₀.toGroup` on `u`. -/
@[simp] theorem toGroup_u {G : Type*} [Group G] (gu gv : G) (hu : gu ^ 4 = 1) (hv : gv ^ 5 = 1)
    (hrel : gu * gv = gv ^ 2 * gu) : toGroup gu gv hu hv hrel u = gu :=
  PresentedGroup.toGroup.of (x := F20Gen.u) _

/-- Evaluation of `F₂₀.toGroup` on `v`. -/
@[simp] theorem toGroup_v {G : Type*} [Group G] (gu gv : G) (hu : gu ^ 4 = 1) (hv : gv ^ 5 = 1)
    (hrel : gu * gv = gv ^ 2 * gu) : toGroup gu gv hu hv hrel v = gv :=
  PresentedGroup.toGroup.of (x := F20Gen.v) _

/-- Homomorphisms out of `F₂₀` are determined by their values on `u` and `v`. -/
theorem hom_ext {G : Type*} [Group G] {φ ψ : F₂₀ →* G} (hu : φ u = ψ u) (hv : φ v = ψ v) :
    φ = ψ :=
  PresentedGroup.ext fun | .u => hu | .v => hv

end F₂₀

/-- Statement of Lagrange's theorem used as an explicit premise in the alternative formalization
`DF_3_2_16'` of Dummit–Foote Exercise 3.2.16 (Appendix A.4, `main.tex:1079-1080`). Proved
unconditionally as `lagrange_theorem`. -/
abbrev df3216Lagrange.{u} : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G), Nat.card H ∣ Nat.card G

/-- Generators for the modular group `M` of order 16 (Appendix A.4, `main.tex:1102`). -/
inductive MGen
  | u
  | v
  deriving DecidableEq, Repr

/-- Defining relators for the modular group `M = ⟨u, v | u² = v⁸ = 1, u v⁵ u⁻¹ v⁻¹ = 1⟩`
(Appendix A.4, `main.tex:1105-1109`). -/
@[expose] def mRels : Set (FreeGroup MGen) :=
  { (FreeGroup.of MGen.u) ^ (2 : ℕ),
    (FreeGroup.of MGen.v) ^ (8 : ℕ),
    (FreeGroup.of MGen.u) * (FreeGroup.of MGen.v) ^ (5 : ℕ) *
      (FreeGroup.of MGen.u) ^ (-1 : ℤ) * (FreeGroup.of MGen.v) ^ (-1 : ℤ) }

/-- The modular group `M` of order 16 defined by generators and relations
(Appendix A.4, `main.tex:1105-1111`). -/
abbrev M : Type := PresentedGroup mRels

namespace M

/-- First generator `u` of `M` (of order 2). -/
abbrev u : M := PresentedGroup.of MGen.u

/-- Second generator `v` of `M` (of order 8). -/
abbrev v : M := PresentedGroup.of MGen.v

/-- The defining relation `u ^ 2 = 1` in `M`. -/
theorem u_pow_two : u ^ 2 = 1 := by
  have h : PresentedGroup.mk mRels ((FreeGroup.of MGen.u) ^ (2 : ℕ)) = 1 :=
    PresentedGroup.one_of_mem (by simp [mRels])
  simpa [u, PresentedGroup.of] using h

/-- The defining relation `v ^ 8 = 1` in `M`. -/
theorem v_pow_eight : v ^ 8 = 1 := by
  have h : PresentedGroup.mk mRels ((FreeGroup.of MGen.v) ^ (8 : ℕ)) = 1 :=
    PresentedGroup.one_of_mem (by simp [mRels])
  simpa [v, PresentedGroup.of] using h

/-- The defining commutation relation `u * v ^ 5 = v * u` in `M`. -/
theorem u_mul_v_pow_five : u * v ^ 5 = v * u := by
  have h : PresentedGroup.mk mRels
      ((FreeGroup.of MGen.u) * (FreeGroup.of MGen.v) ^ (5 : ℕ) *
        (FreeGroup.of MGen.u) ^ (-1 : ℤ) * (FreeGroup.of MGen.v) ^ (-1 : ℤ)) = 1 :=
    PresentedGroup.one_of_mem (by simp [mRels])
  have h' : u * v ^ 5 * u⁻¹ * v⁻¹ = 1 := by
    simpa [u, v, PresentedGroup.of, zpow_neg, zpow_one] using h
  calc
    u * v ^ 5 = (u * v ^ 5 * u⁻¹ * v⁻¹) * v * u := by group
    _ = 1 * v * u := by rw [h']
    _ = v * u := by group

/-- Derived commutation relation `u * v = v ^ 5 * u` in `M`. -/
theorem u_mul_v : u * v = v ^ 5 * u := by
  have hu2 : u * u = 1 := by simpa [sq] using u_pow_two
  have h5 : u * v ^ 5 = v * u := u_mul_v_pow_five
  have hinv : u * (v ^ 5 * u) = v := by
    calc
      u * (v ^ 5 * u) = (u * v ^ 5) * u := by group
      _ = (v * u) * u := by rw [h5]
      _ = v * (u * u) := by group
      _ = v := by rw [hu2, mul_one]
  calc
    u * v = u * (u * (v ^ 5 * u)) := by rw [hinv]
    _ = (u * u) * (v ^ 5 * u) := by group
    _ = v ^ 5 * u := by rw [hu2, one_mul]

/-- Universal property of `M` constructing a homomorphism from generator images satisfying
the defining relations. -/
def toGroup {G : Type*} [Group G] (gu gv : G) (hu : gu ^ 2 = 1) (hv : gv ^ 8 = 1)
    (hrel : gu * gv ^ 5 = gv * gu) : M →* G :=
  PresentedGroup.toGroup (f := fun | .u => gu | .v => gv) <| by
    intro r hr
    rcases hr with rfl | rfl | rfl
    · simp [hu]
    · simp [hv]
    · have h' : gu * gv ^ 5 * gu⁻¹ * gv⁻¹ = 1 := by
        calc
          gu * gv ^ 5 * gu⁻¹ * gv⁻¹ = (gv * gu) * gu⁻¹ * gv⁻¹ := by rw [hrel]
          _ = 1 := by group
      simpa [zpow_neg, zpow_one] using h'

/-- Evaluation of `M.toGroup` on `u`. -/
@[simp] theorem toGroup_u {G : Type*} [Group G] (gu gv : G) (hu : gu ^ 2 = 1) (hv : gv ^ 8 = 1)
    (hrel : gu * gv ^ 5 = gv * gu) : toGroup gu gv hu hv hrel u = gu :=
  PresentedGroup.toGroup.of (x := MGen.u) _

/-- Evaluation of `M.toGroup` on `v`. -/
@[simp] theorem toGroup_v {G : Type*} [Group G] (gu gv : G) (hu : gu ^ 2 = 1) (hv : gv ^ 8 = 1)
    (hrel : gu * gv ^ 5 = gv * gu) : toGroup gu gv hu hv hrel v = gv :=
  PresentedGroup.toGroup.of (x := MGen.v) _

/-- Homomorphisms out of `M` are determined by their values on `u` and `v`. -/
theorem hom_ext {G : Type*} [Group G] {φ ψ : M →* G} (hu : φ u = ψ u) (hv : φ v = ψ v) :
    φ = ψ :=
  PresentedGroup.ext fun | .u => hu | .v => hv

end M

/-- Generators for the quasidihedral group `QD` of order 16 (Appendix A.4, `main.tex:1177`). -/
inductive QDGen
  | σ
  | τ
  deriving DecidableEq, Repr

/-- Defining relators for the quasidihedral group `QD = ⟨σ, τ | σ⁸ = τ² = 1, σ τ = τ σ³⟩`
(Appendix A.4, `main.tex:1180-1184`). -/
@[expose] def qdRels : Set (FreeGroup QDGen) :=
  { (FreeGroup.of QDGen.σ) ^ (8 : ℕ),
    (FreeGroup.of QDGen.τ) ^ (2 : ℕ),
    (FreeGroup.of QDGen.σ) * (FreeGroup.of QDGen.τ) *
      (FreeGroup.of QDGen.σ) ^ (-3 : ℤ) * (FreeGroup.of QDGen.τ) ^ (-1 : ℤ) }

/-- The quasidihedral group `QD` of order 16 defined by generators and relations
(Appendix A.4, `main.tex:1180-1186`). -/
abbrev QD : Type := PresentedGroup qdRels

namespace QD

/-- Canonical generator image from `QDGen` into `QD` (`main.tex:1189`). -/
abbrev of (x : QDGen) : QD := PresentedGroup.of x

/-- Rotation generator `σ` of `QD` (of order 8, `main.tex:1191`). -/
abbrev σ : QD := PresentedGroup.of QDGen.σ

/-- Reflection generator `τ` of `QD` (of order 2, `main.tex:1192`). -/
abbrev τ : QD := PresentedGroup.of QDGen.τ

/-- The defining relation `σ ^ 8 = 1` in `QD`. -/
theorem sigma_pow_eight : σ ^ 8 = 1 := by
  have h : PresentedGroup.mk qdRels ((FreeGroup.of QDGen.σ) ^ (8 : ℕ)) = 1 :=
    PresentedGroup.one_of_mem (by simp [qdRels])
  simpa [σ, PresentedGroup.of] using h

/-- The defining relation `τ ^ 2 = 1` in `QD`. -/
theorem tau_pow_two : τ ^ 2 = 1 := by
  have h : PresentedGroup.mk qdRels ((FreeGroup.of QDGen.τ) ^ (2 : ℕ)) = 1 :=
    PresentedGroup.one_of_mem (by simp [qdRels])
  simpa [τ, PresentedGroup.of] using h

/-- The defining commutation relation `σ * τ = τ * σ ^ 3` in `QD`. -/
theorem sigma_mul_tau : σ * τ = τ * σ ^ 3 := by
  have h : PresentedGroup.mk qdRels
      ((FreeGroup.of QDGen.σ) * (FreeGroup.of QDGen.τ) *
        (FreeGroup.of QDGen.σ) ^ (-3 : ℤ) * (FreeGroup.of QDGen.τ) ^ (-1 : ℤ)) = 1 :=
    PresentedGroup.one_of_mem (by simp [qdRels])
  have h' : σ * τ * (σ ^ 3)⁻¹ * τ⁻¹ = 1 := by
    simpa [σ, τ, PresentedGroup.of, zpow_neg, zpow_one, zpow_ofNat] using h
  calc
    σ * τ = (σ * τ * (σ ^ 3)⁻¹ * τ⁻¹) * τ * σ ^ 3 := by group
    _ = 1 * τ * σ ^ 3 := by rw [h']
    _ = τ * σ ^ 3 := by group

/-- Derived commutation relation `τ * σ = σ ^ 3 * τ` in `QD`. -/
theorem tau_mul_sigma : τ * σ = σ ^ 3 * τ := by
  have hτ2 : τ * τ = 1 := by simpa [sq] using tau_pow_two
  have hst : σ * τ = τ * σ ^ 3 := sigma_mul_tau
  have h3 : τ * (σ ^ 3 * τ) = σ := by
    calc
      τ * (σ ^ 3 * τ) = (τ * σ ^ 3) * τ := by group
      _ = (σ * τ) * τ := by rw [hst]
      _ = σ * (τ * τ) := by group
      _ = σ := by rw [hτ2, mul_one]
  calc
    τ * σ = τ * (τ * (σ ^ 3 * τ)) := by rw [h3]
    _ = (τ * τ) * (σ ^ 3 * τ) := by group
    _ = σ ^ 3 * τ := by rw [hτ2, one_mul]

/-- Universal property of `QD` constructing a homomorphism from generator images satisfying
the defining relations. -/
def toGroup {G : Type*} [Group G] (gσ gτ : G) (hσ : gσ ^ 8 = 1) (hτ : gτ ^ 2 = 1)
    (hrel : gσ * gτ = gτ * gσ ^ 3) : QD →* G :=
  PresentedGroup.toGroup (f := fun | .σ => gσ | .τ => gτ) <| by
    intro r hr
    rcases hr with rfl | rfl | rfl
    · simp [hσ]
    · simp [hτ]
    · have h' : gσ * gτ * (gσ ^ 3)⁻¹ * gτ⁻¹ = 1 := by
        calc
          gσ * gτ * (gσ ^ 3)⁻¹ * gτ⁻¹ = (gτ * gσ ^ 3) * (gσ ^ 3)⁻¹ * gτ⁻¹ := by rw [hrel]
          _ = 1 := by group
      simpa [zpow_neg, zpow_one, zpow_ofNat] using h'

/-- Evaluation of `QD.toGroup` on `σ`. -/
@[simp] theorem toGroup_sigma {G : Type*} [Group G] (gσ gτ : G) (hσ : gσ ^ 8 = 1)
    (hτ : gτ ^ 2 = 1) (hrel : gσ * gτ = gτ * gσ ^ 3) : toGroup gσ gτ hσ hτ hrel σ = gσ :=
  PresentedGroup.toGroup.of (x := QDGen.σ) _

/-- Evaluation of `QD.toGroup` on `τ`. -/
@[simp] theorem toGroup_tau {G : Type*} [Group G] (gσ gτ : G) (hσ : gσ ^ 8 = 1)
    (hτ : gτ ^ 2 = 1) (hrel : gσ * gτ = gτ * gσ ^ 3) : toGroup gσ gτ hσ hτ hrel τ = gτ :=
  PresentedGroup.toGroup.of (x := QDGen.τ) _

/-- Homomorphisms out of `QD` are determined by their values on `σ` and `τ`. -/
theorem hom_ext {G : Type*} [Group G] {φ ψ : QD →* G} (hσ : φ σ = ψ σ) (hτ : φ τ = ψ τ) :
    φ = ψ :=
  PresentedGroup.ext fun | .σ => hσ | .τ => hτ

end QD

/-- Explicit generating sets (each of size `≤ 2`) for the six missing vertices `A₀, …, A₅`
in the subgroup lattice of `QD` (Figure 2 & Appendix A.4, `main.tex:1194-1200`). -/
@[expose] def df2511Ans : Fin 6 → Set QD
  | 0 => {QD.σ ^ 4, QD.τ * QD.σ ^ 2}
  | 1 => {QD.σ ^ 2}
  | 2 => {QD.σ * QD.τ}
  | 3 => {QD.τ * QD.σ}
  | 4 => {QD.σ ^ 2 * QD.τ}
  | 5 => {QD.σ ^ 4 * QD.τ}

/-- Generating set of `A₀` in `df2511Ans`. -/
theorem df2511Ans_zero : df2511Ans 0 = {QD.σ ^ 4, QD.τ * QD.σ ^ 2} := rfl

/-- Generating set of `A₁` in `df2511Ans`. -/
theorem df2511Ans_one : df2511Ans 1 = {QD.σ ^ 2} := rfl

/-- Generating set of `A₂` in `df2511Ans`. -/
theorem df2511Ans_two : df2511Ans 2 = {QD.σ * QD.τ} := rfl

/-- Generating set of `A₃` in `df2511Ans`. -/
theorem df2511Ans_three : df2511Ans 3 = {QD.τ * QD.σ} := rfl

/-- Generating set of `A₄` in `df2511Ans`. -/
theorem df2511Ans_four : df2511Ans 4 = {QD.σ ^ 2 * QD.τ} := rfl

/-- Generating set of `A₅` in `df2511Ans`. -/
theorem df2511Ans_five : df2511Ans 5 = {QD.σ ^ 4 * QD.τ} := rfl

/-- The six subgroups `A₀, …, A₅` of `QD` generated by `df2511Ans`
(Appendix A.4, `main.tex:1202`). -/
@[expose] def df2511Groups : Fin 6 → Subgroup QD := fun i ↦ Subgroup.closure (df2511Ans i)

/-- Maximal subgroup `G₀ = ⟨σ², τ⟩` of `QD` (`main.tex:1204`). -/
@[expose] def qdG₀ : Subgroup QD := Subgroup.closure {QD.σ ^ 2, QD.τ}

/-- Maximal subgroup `G₁ = ⟨σ⟩` of `QD` (`main.tex:1206`). -/
@[expose] def qdG₁ : Subgroup QD := Subgroup.closure {QD.σ}

/-- Maximal subgroup `G₂ = ⟨σ², τ σ⟩` of `QD` (`main.tex:1208`). -/
@[expose] def qdG₂ : Subgroup QD := Subgroup.closure {QD.σ ^ 2, QD.τ * QD.σ}

/-- Order-4 subgroup `H₀ = ⟨σ⁴, τ⟩` of `QD` (`main.tex:1210`). -/
@[expose] def qdH₀ : Subgroup QD := Subgroup.closure {QD.σ ^ 4, QD.τ}

/-- Order-2 subgroup `H₁ = ⟨τ σ²⟩` of `QD` (`main.tex:1212`). -/
@[expose] def qdH₁ : Subgroup QD := Subgroup.closure {QD.τ * QD.σ ^ 2}

/-- Order-2 subgroup `H₂ = ⟨τ⟩` of `QD` (`main.tex:1214`). -/
@[expose] def qdH₂ : Subgroup QD := Subgroup.closure {QD.τ}

/-- Central order-2 subgroup `H₃ = ⟨σ⁴⟩` of `QD` (`main.tex:1216`). -/
@[expose] def qdH₃ : Subgroup QD := Subgroup.closure {QD.σ ^ 4}

end

end Papers.arxiv_2606_02588
