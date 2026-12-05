module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thao Nhi Nguyen Huynh, Viet Khanh Huynh,
   "Lie Ideals and Lie Derivations of the Algebraic Toeplitz Algebra", arXiv:2609.04745,
   https://arxiv.org/abs/2609.04745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeavittPathAlgebra.Basic.Universal
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.Abel

/-!
# The Algebraic Toeplitz Algebra, Jacobson Generators, and Finitary Matrix Ideal

This module defines the Toeplitz quiver `E_T`, realizes the algebraic Toeplitz algebra
`ToeplitzAlgebra K = L_K(E_T)` via `TauCeti.leavittPathAlgebra`, establishes the Jacobson
generators `X, Y` satisfying `XY = 1` together with their universal property, and constructs the
`0`-based finitary matrix units `FMat K i j` (corresponding to `F_{i+1,j+1}` in 1-based indexing)
and the two-sided ideal `FIdeal K = I(w)`.

## Main declarations

* `ToeplitzVertex`, `ToeplitzArrow`, `loopArrow`, `sinkArrow`, `ToeplitzAlgebra`: the Toeplitz
  graph `E_T` and its Leavitt path algebra `L_K(E_T)`.
* `vIdem`, `wIdem`, `eGen`, `eStar`, `fGen`, `fStar`, `XGen`, `YGen`: canonical Cuntz--Krieger
  and Jacobson generators (`XY = 1`, `YX = v`) generating `ToeplitzAlgebra K`.
* `mkToeplitzCKFamily`, `mkJacobsonAlgHom`, `toeplitz_algHom_ext`, `toeplitz_algHom_ext_XY`:
  universal lifting and extensionality for `ToeplitzAlgebra K`.
* `αPath`, `αStarPath`, `FMat`, `FMat_mul_FMat`, `FIdeal`, `FSubmodule`,
  `mem_FIdeal_iff_mem_FSubmodule`, `FNonUnitalAlg`, `FLieIdeal`: sink-ending paths, matrix units,
  and the finitary two-sided/Lie ideal `F = I(w)`.

## Source correspondence

Corresponds to `Lie_ideals_of_Toeplitz_algebra.tex.tex`
(`arXiv:2609.04745`), Sections 1--3:
* TikZ graph `E_T` (Section 1, L66-76) — `ToeplitzVertex`, `instQuiverToeplitzVertex`.
* Jacobson isomorphism `L_K(E_T) ≅ K⟨X,Y | XY = 1⟩` (Section 1, L77) — `XGen`, `YGen`,
  `adjoin_XGen_YGen`, `mkJacobsonAlgHom`.
* Definition (Leavitt path algebras, Section 2, L102-111) — `ToeplitzAlgebra`,
  `mkToeplitzCKFamily`, `toeplitz_algHom_ext`.
* `lem:matrix-units` (L136-138) — `FMat_mul_FMat`, `mem_FIdeal_iff_mem_FSubmodule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04745

open TauCeti TauCeti.LeavittPathAlgebra

universe u

/-! ### 1. The Toeplitz graph `E_T`, Cuntz--Krieger family, and Jacobson presentation -/

/-- The two vertices of the Toeplitz graph `E_T`: the regular vertex `v` and the sink `w`. -/
inductive ToeplitzVertex : Type
  | v : ToeplitzVertex
  | w : ToeplitzVertex
  deriving DecidableEq

namespace ToeplitzVertex

instance instFintype : Fintype ToeplitzVertex where
  elems := {.v, .w}
  complete x := by cases x <;> simp

@[simp] theorem univ_eq : (Finset.univ : Finset ToeplitzVertex) = {.v, .w} := by
  ext x; cases x <;> simp

theorem v_ne_w : ToeplitzVertex.v ≠ ToeplitzVertex.w := by decide

end ToeplitzVertex

/-- Arrows of the Toeplitz graph `E_T`: a loop `e : v ⟶ v` and an edge `f : v ⟶ w`. -/
inductive ToeplitzArrow : ToeplitzVertex → ToeplitzVertex → Type
  | loop : ToeplitzArrow .v .v
  | sink : ToeplitzArrow .v .w
  deriving DecidableEq

instance instQuiverToeplitzVertex : Quiver ToeplitzVertex where
  Hom := ToeplitzArrow

/-- The loop arrow `e : v ⟶ v` in `E_T`. -/
@[expose] def loopArrow : ToeplitzVertex.v ⟶ ToeplitzVertex.v := ToeplitzArrow.loop

/-- The sink-directed arrow `f : v ⟶ w` in `E_T`. -/
@[expose] def sinkArrow : ToeplitzVertex.v ⟶ ToeplitzVertex.w := ToeplitzArrow.sink

instance instFintypeStarV : Fintype (Quiver.Star ToeplitzVertex.v) where
  elems := Finset.cons ⟨ToeplitzVertex.v, loopArrow⟩ {⟨ToeplitzVertex.w, sinkArrow⟩} (by
    rw [Finset.mem_singleton]; rintro ⟨⟩)
  complete := by
    rintro ⟨u, a⟩
    cases a
    · exact Finset.mem_cons_self _ _
    · exact Finset.mem_cons_of_mem (Finset.mem_singleton_self _)

private theorem univ_starV_eq :
    (Finset.univ : Finset (Quiver.Star ToeplitzVertex.v)) =
      Finset.cons ⟨ToeplitzVertex.v, loopArrow⟩ {⟨ToeplitzVertex.w, sinkArrow⟩} (by
        rw [Finset.mem_singleton]; rintro ⟨⟩) := by
  ext ⟨u, a⟩
  cases a <;> simp [loopArrow, sinkArrow]

instance instIsEmptyStarW : IsEmpty (Quiver.Star ToeplitzVertex.w) :=
  ⟨fun ⟨_, a⟩ ↦ by cases a⟩

/-- `v` is a regular vertex of `E_T` with two outgoing arrows `loopArrow` and `sinkArrow`. -/
theorem isRegularVertex_v : Quiver.IsRegularVertex ToeplitzVertex.v :=
  ⟨⟨⟨.v, loopArrow⟩⟩, Finite.of_fintype _⟩

/-- `w` is a sink of `E_T`. -/
theorem isSink_w : IsEmpty (Quiver.Star ToeplitzVertex.w) := inferInstance

/-- The algebraic Toeplitz algebra `T_K = L_K(E_T)` over a commutative ring `K`. -/
noncomputable abbrev ToeplitzAlgebra (K : Type u) [CommRing K] : Type u :=
  TauCeti.leavittPathAlgebra K ToeplitzVertex

section Generators

variable (K : Type u) [CommRing K]

/-- The regular-vertex idempotent `v` in `ToeplitzAlgebra K`. -/
noncomputable def vIdem : ToeplitzAlgebra K := vertex K ToeplitzVertex.v
theorem vIdem_def : vIdem K = vertex K ToeplitzVertex.v := by rw [vIdem]

/-- The sink idempotent `w` in `ToeplitzAlgebra K`. -/
noncomputable def wIdem : ToeplitzAlgebra K := vertex K ToeplitzVertex.w
theorem wIdem_def : wIdem K = vertex K ToeplitzVertex.w := by rw [wIdem]

/-- The real loop generator `e` (degree `+1`) in `ToeplitzAlgebra K`. -/
noncomputable def eGen : ToeplitzAlgebra K := ghostArrow K loopArrow
theorem eGen_def : eGen K = ghostArrow K loopArrow := by rw [eGen]

/-- The ghost loop generator `e^*` (degree `-1`) in `ToeplitzAlgebra K`. -/
noncomputable def eStar : ToeplitzAlgebra K := realArrow K loopArrow
theorem eStar_def : eStar K = realArrow K loopArrow := by rw [eStar]

/-- The real sink edge generator `f` (degree `+1`) in `ToeplitzAlgebra K`. -/
noncomputable def fGen : ToeplitzAlgebra K := ghostArrow K sinkArrow
theorem fGen_def : fGen K = ghostArrow K sinkArrow := by rw [fGen]

/-- The ghost sink edge generator `f^*` (degree `-1`) in `ToeplitzAlgebra K`. -/
noncomputable def fStar : ToeplitzAlgebra K := realArrow K sinkArrow
theorem fStar_def : fStar K = realArrow K sinkArrow := by rw [fStar]

/-- The Jacobson generator `X = e^* + f^*` satisfying `X * Y = 1`. -/
noncomputable def XGen : ToeplitzAlgebra K := eStar K + fStar K
theorem XGen_def : XGen K = eStar K + fStar K := by rw [XGen]

/-- The Jacobson generator `Y = e + f` satisfying `X * Y = 1` and `Y * X = v`. -/
noncomputable def YGen : ToeplitzAlgebra K := eGen K + fGen K
theorem YGen_def : YGen K = eGen K + fGen K := by rw [YGen]

@[simp] theorem vIdem_add_wIdem : vIdem K + wIdem K = 1 := by
  have h := sum_vertex K (E := ToeplitzVertex)
  rw [ToeplitzVertex.univ_eq, Finset.sum_pair ToeplitzVertex.v_ne_w] at h
  simpa only [vIdem_def, wIdem_def] using h

@[simp] theorem wIdem_add_vIdem : wIdem K + vIdem K = 1 := by
  rw [add_comm, vIdem_add_wIdem]

@[simp] theorem vIdem_mul_self : vIdem K * vIdem K = vIdem K := by
  rw [vIdem_def, vertex_mul_self]
@[simp] theorem wIdem_mul_self : wIdem K * wIdem K = wIdem K := by
  rw [wIdem_def, vertex_mul_self]
@[simp] theorem vIdem_mul_wIdem : vIdem K * wIdem K = 0 := by
  rw [vIdem_def, wIdem_def]; exact vertex_mul_vertex_of_ne K ToeplitzVertex.v_ne_w
@[simp] theorem wIdem_mul_vIdem : wIdem K * vIdem K = 0 := by
  rw [vIdem_def, wIdem_def]; exact vertex_mul_vertex_of_ne K ToeplitzVertex.v_ne_w.symm

@[simp] theorem vIdem_mul_eGen : vIdem K * eGen K = eGen K := by
  rw [vIdem_def, eGen_def, vertex_mul_ghostArrow]
@[simp] theorem eGen_mul_vIdem : eGen K * vIdem K = eGen K := by
  rw [vIdem_def, eGen_def, ghostArrow_mul_vertex]
@[simp] theorem vIdem_mul_eStar : vIdem K * eStar K = eStar K := by
  rw [vIdem_def, eStar_def, vertex_mul_realArrow]
@[simp] theorem eStar_mul_vIdem : eStar K * vIdem K = eStar K := by
  rw [vIdem_def, eStar_def, realArrow_mul_vertex]
@[simp] theorem vIdem_mul_fGen : vIdem K * fGen K = fGen K := by
  rw [vIdem_def, fGen_def, vertex_mul_ghostArrow]
@[simp] theorem fGen_mul_wIdem : fGen K * wIdem K = fGen K := by
  rw [wIdem_def, fGen_def, ghostArrow_mul_vertex]
@[simp] theorem wIdem_mul_fStar : wIdem K * fStar K = fStar K := by
  rw [wIdem_def, fStar_def, vertex_mul_realArrow]
@[simp] theorem fStar_mul_vIdem : fStar K * vIdem K = fStar K := by
  rw [vIdem_def, fStar_def, realArrow_mul_vertex]

@[simp] theorem wIdem_mul_eGen : wIdem K * eGen K = 0 := by
  rw [← vIdem_mul_eGen, ← mul_assoc, wIdem_mul_vIdem, zero_mul]
@[simp] theorem eGen_mul_wIdem : eGen K * wIdem K = 0 := by
  rw [← eGen_mul_vIdem, mul_assoc, vIdem_mul_wIdem, mul_zero]
@[simp] theorem wIdem_mul_eStar : wIdem K * eStar K = 0 := by
  rw [← vIdem_mul_eStar, ← mul_assoc, wIdem_mul_vIdem, zero_mul]
@[simp] theorem eStar_mul_wIdem : eStar K * wIdem K = 0 := by
  rw [← eStar_mul_vIdem, mul_assoc, vIdem_mul_wIdem, mul_zero]
@[simp] theorem wIdem_mul_fGen : wIdem K * fGen K = 0 := by
  rw [← vIdem_mul_fGen, ← mul_assoc, wIdem_mul_vIdem, zero_mul]
@[simp] theorem fGen_mul_vIdem : fGen K * vIdem K = 0 := by
  rw [← fGen_mul_wIdem, mul_assoc, wIdem_mul_vIdem, mul_zero]
@[simp] theorem vIdem_mul_fStar : vIdem K * fStar K = 0 := by
  rw [← wIdem_mul_fStar, ← mul_assoc, vIdem_mul_wIdem, zero_mul]
@[simp] theorem fStar_mul_wIdem : fStar K * wIdem K = 0 := by
  rw [← fStar_mul_vIdem, mul_assoc, vIdem_mul_wIdem, mul_zero]

@[simp] theorem eStar_mul_eGen : eStar K * eGen K = vIdem K := by
  rw [eStar_def, eGen_def, vIdem_def, realArrow_mul_ghostArrow_self]
@[simp] theorem fStar_mul_fGen : fStar K * fGen K = wIdem K := by
  rw [fStar_def, fGen_def, wIdem_def, realArrow_mul_ghostArrow_self]
@[simp] theorem eStar_mul_fGen : eStar K * fGen K = 0 := by
  rw [eStar_def, fGen_def]
  exact realArrow_mul_ghostArrow_of_ne K loopArrow sinkArrow (by rintro ⟨⟩)
@[simp] theorem fStar_mul_eGen : fStar K * eGen K = 0 := by
  rw [fStar_def, eGen_def]
  exact realArrow_mul_ghostArrow_of_ne K sinkArrow loopArrow (by rintro ⟨⟩)

@[simp] theorem fStar_mul_fStar : fStar K * fStar K = 0 := by
  calc fStar K * fStar K = (fStar K * vIdem K) * fStar K := by rw [fStar_mul_vIdem]
  _ = fStar K * (vIdem K * fStar K) := mul_assoc _ _ _
  _ = 0 := by rw [vIdem_mul_fStar, mul_zero]
@[simp] theorem fGen_mul_fGen : fGen K * fGen K = 0 := by
  calc fGen K * fGen K = (fGen K * wIdem K) * fGen K := by rw [fGen_mul_wIdem]
  _ = fGen K * (wIdem K * fGen K) := mul_assoc _ _ _
  _ = 0 := by rw [wIdem_mul_fGen, mul_zero]
@[simp] theorem fGen_mul_eGen : fGen K * eGen K = 0 := by
  rw [← fGen_mul_wIdem, mul_assoc, wIdem_mul_eGen, mul_zero]
@[simp] theorem eStar_mul_fStar : eStar K * fStar K = 0 := by
  rw [← eStar_mul_vIdem, mul_assoc, vIdem_mul_fStar, mul_zero]
@[simp] theorem eGen_mul_fStar : eGen K * fStar K = 0 := by
  rw [← eGen_mul_vIdem, mul_assoc, vIdem_mul_fStar, mul_zero]
@[simp] theorem fGen_mul_eStar : fGen K * eStar K = 0 := by
  rw [← fGen_mul_wIdem, mul_assoc, wIdem_mul_eStar, mul_zero]

/-- The CK2 relation at the regular vertex `v`: `e * e^* + f * f^* = v`. -/
theorem eGen_mul_eStar_add_fGen_mul_fStar :
    eGen K * eStar K + fGen K * fStar K = vIdem K := by
  have h := (vertex_eq_sum_ghostArrow_mul_realArrow K ToeplitzVertex.v isRegularVertex_v).symm
  rw [univ_starV_eq, Finset.sum_cons, Finset.sum_singleton] at h
  simpa only [← eGen_def, ← eStar_def, ← fGen_def, ← fStar_def, ← vIdem_def] using h

theorem fGen_mul_fStar_eq : fGen K * fStar K = vIdem K - eGen K * eStar K := by
  rw [← eGen_mul_eStar_add_fGen_mul_fStar K]; abel

theorem eGen_mul_eStar_eq : eGen K * eStar K = vIdem K - fGen K * fStar K := by
  rw [← eGen_mul_eStar_add_fGen_mul_fStar K]; abel

@[simp] theorem XGen_mul_YGen : XGen K * YGen K = 1 := by
  rw [XGen_def, YGen_def, add_mul, mul_add, mul_add, eStar_mul_eGen, eStar_mul_fGen,
    fStar_mul_eGen, fStar_mul_fGen, add_zero, zero_add, vIdem_add_wIdem]

@[simp] theorem YGen_mul_XGen : YGen K * XGen K = vIdem K := by
  rw [XGen_def, YGen_def, add_mul, mul_add, mul_add, eGen_mul_fStar, fGen_mul_eStar]
  simp [eGen_mul_eStar_add_fGen_mul_fStar]

@[simp] theorem YGen_mul_vIdem : YGen K * vIdem K = eGen K := by
  rw [YGen_def, add_mul, eGen_mul_vIdem, fGen_mul_vIdem, add_zero]
@[simp] theorem YGen_mul_wIdem : YGen K * wIdem K = fGen K := by
  rw [YGen_def, add_mul, eGen_mul_wIdem, fGen_mul_wIdem, zero_add]
@[simp] theorem vIdem_mul_XGen : vIdem K * XGen K = eStar K := by
  rw [XGen_def, mul_add, vIdem_mul_eStar, vIdem_mul_fStar, add_zero]
@[simp] theorem wIdem_mul_XGen : wIdem K * XGen K = fStar K := by
  rw [XGen_def, mul_add, wIdem_mul_eStar, wIdem_mul_fStar, zero_add]

/-- The Jacobson elements `X` and `Y` generate `ToeplitzAlgebra K` as a `K`-algebra. -/
theorem adjoin_XGen_YGen :
    Algebra.adjoin K ({XGen K, YGen K} : Set (ToeplitzAlgebra K)) = ⊤ := by
  rw [eq_top_iff, ← adjoin_generators K ToeplitzVertex]
  refine Algebra.adjoin_le ?_
  have hX : XGen K ∈ Algebra.adjoin K ({XGen K, YGen K} : Set (ToeplitzAlgebra K)) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hY : YGen K ∈ Algebra.adjoin K ({XGen K, YGen K} : Set (ToeplitzAlgebra K)) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hv : vIdem K ∈ Algebra.adjoin K ({XGen K, YGen K} : Set (ToeplitzAlgebra K)) := by
    rw [← YGen_mul_XGen]; exact Subalgebra.mul_mem _ hY hX
  have hw : wIdem K ∈ Algebra.adjoin K ({XGen K, YGen K} : Set (ToeplitzAlgebra K)) := by
    rw [show wIdem K = 1 - vIdem K from eq_sub_of_add_eq' (vIdem_add_wIdem K)]
    exact Subalgebra.sub_mem _ (Subalgebra.one_mem _) hv
  rintro _ ((⟨u, rfl⟩ | ⟨⟨u, u', a⟩, rfl⟩) | ⟨⟨u, u', a⟩, rfl⟩)
  · cases u
    · exact hv
    · exact hw
  · cases a
    · dsimp only
      rw [show realArrow K ToeplitzArrow.loop = vIdem K * XGen K from by
        rw [vIdem_mul_XGen, eStar_def]; rfl]
      exact Subalgebra.mul_mem _ hv hX
    · dsimp only
      rw [show realArrow K ToeplitzArrow.sink = wIdem K * XGen K from by
        rw [wIdem_mul_XGen, fStar_def]; rfl]
      exact Subalgebra.mul_mem _ hw hX
  · cases a
    · dsimp only
      rw [show ghostArrow K ToeplitzArrow.loop = YGen K * vIdem K from by
        rw [YGen_mul_vIdem, eGen_def]; rfl]
      exact Subalgebra.mul_mem _ hY hv
    · dsimp only
      rw [show ghostArrow K ToeplitzArrow.sink = YGen K * wIdem K from by
        rw [YGen_mul_wIdem, fGen_def]; rfl]
      exact Subalgebra.mul_mem _ hY hw

/-- Construct a `CuntzKriegerFamily ToeplitzVertex A` from explicit images of
`v, w, e, e^*, f, f^*` satisfying the Toeplitz algebra relations. -/
def mkToeplitzCKFamily {A : Type*} [Ring A]
    (pv pw pe peStar pf pfStar : A)
    (hvw : pv + pw = 1) (hpv : pv * pv = pv) (hpw : pw * pw = pw)
    (hvp : pv * pw = 0) (hwv : pw * pv = 0)
    (hpe1 : pv * pe = pe) (hpe2 : pe * pv = pe)
    (hpes1 : pv * peStar = peStar) (hpes2 : peStar * pv = peStar)
    (hpf1 : pv * pf = pf) (hpf2 : pf * pw = pf)
    (hpfs1 : pw * pfStar = pfStar) (hpfs2 : pfStar * pv = pfStar)
    (hee : peStar * pe = pv) (hff : pfStar * pf = pw)
    (hef : peStar * pf = 0) (hfe : pfStar * pe = 0)
    (hck2 : pv = pe * peStar + pf * pfStar) :
    CuntzKriegerFamily ToeplitzVertex A where
  vertex | .v => pv | .w => pw
  realArrow {u v'} a := match u, v', a with | .v, .v, .loop => peStar | .v, .w, .sink => pfStar
  ghostArrow {u v'} a := match u, v', a with | .v, .v, .loop => pe | .v, .w, .sink => pf
  vertex_idem u := by cases u <;> [exact hpv; exact hpw]
  vertex_ortho {u v'} huv := by
    cases u <;> cases v'
    · exact (huv rfl).elim
    · exact hvp
    · exact hwv
    · exact (huv rfl).elim
  sum_vertex := by
    intro inst
    rw [Subsingleton.elim inst ToeplitzVertex.instFintype, ToeplitzVertex.univ_eq,
      Finset.sum_pair ToeplitzVertex.v_ne_w]
    exact hvw
  vertex_mul_realArrow a := by cases a <;> [exact hpes1; exact hpfs1]
  realArrow_mul_vertex a := by cases a <;> [exact hpes2; exact hpfs2]
  vertex_mul_ghostArrow a := by cases a <;> [exact hpe1; exact hpf1]
  ghostArrow_mul_vertex a := by cases a <;> [exact hpe2; exact hpf2]
  ck_one_diag a := by cases a <;> [exact hee; exact hff]
  ck_one_offDiag {u v1 v2} a b hab := by
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact hef
    · exact hfe
    · exact (hab rfl).elim
  ck_two u hu := by
    intro inst
    cases u
    · rw [Subsingleton.elim inst instFintypeStarV, univ_starV_eq, Finset.sum_cons,
        Finset.sum_singleton]
      exact hck2
    · exact ((isSink_w).false ⟨_, (hu.1).some.2⟩).elim

section
variable {A : Type*} [Ring A]
  (pv pw pe peStar pf pfStar : A)
  (hvw : pv + pw = 1) (hpv : pv * pv = pv) (hpw : pw * pw = pw)
  (hvp : pv * pw = 0) (hwv : pw * pv = 0)
  (hpe1 : pv * pe = pe) (hpe2 : pe * pv = pe)
  (hpes1 : pv * peStar = peStar) (hpes2 : peStar * pv = peStar)
  (hpf1 : pv * pf = pf) (hpf2 : pf * pw = pf)
  (hpfs1 : pw * pfStar = pfStar) (hpfs2 : pfStar * pv = pfStar)
  (hee : peStar * pe = pv) (hff : pfStar * pf = pw)
  (hef : peStar * pf = 0) (hfe : pfStar * pe = 0)
  (hck2 : pv = pe * peStar + pf * pfStar)

@[simp] theorem mkToeplitzCKFamily_vertex_v :
    (mkToeplitzCKFamily pv pw pe peStar pf pfStar hvw hpv hpw hvp hwv
      hpe1 hpe2 hpes1 hpes2 hpf1 hpf2 hpfs1 hpfs2 hee hff hef hfe hck2).vertex .v = pv := by
  dsimp only [mkToeplitzCKFamily]

@[simp] theorem mkToeplitzCKFamily_vertex_w :
    (mkToeplitzCKFamily pv pw pe peStar pf pfStar hvw hpv hpw hvp hwv
      hpe1 hpe2 hpes1 hpes2 hpf1 hpf2 hpfs1 hpfs2 hee hff hef hfe hck2).vertex .w = pw := by
  dsimp only [mkToeplitzCKFamily]

@[simp] theorem mkToeplitzCKFamily_realArrow_loop :
    (mkToeplitzCKFamily pv pw pe peStar pf pfStar hvw hpv hpw hvp hwv
      hpe1 hpe2 hpes1 hpes2 hpf1 hpf2 hpfs1 hpfs2 hee hff hef hfe hck2).realArrow loopArrow =
        peStar := by
  dsimp only [mkToeplitzCKFamily, loopArrow]

@[simp] theorem mkToeplitzCKFamily_realArrow_sink :
    (mkToeplitzCKFamily pv pw pe peStar pf pfStar hvw hpv hpw hvp hwv
      hpe1 hpe2 hpes1 hpes2 hpf1 hpf2 hpfs1 hpfs2 hee hff hef hfe hck2).realArrow sinkArrow =
        pfStar := by
  dsimp only [mkToeplitzCKFamily, sinkArrow]

@[simp] theorem mkToeplitzCKFamily_ghostArrow_loop :
    (mkToeplitzCKFamily pv pw pe peStar pf pfStar hvw hpv hpw hvp hwv
      hpe1 hpe2 hpes1 hpes2 hpf1 hpf2 hpfs1 hpfs2 hee hff hef hfe hck2).ghostArrow loopArrow =
        pe := by
  dsimp only [mkToeplitzCKFamily, loopArrow]

@[simp] theorem mkToeplitzCKFamily_ghostArrow_sink :
    (mkToeplitzCKFamily pv pw pe peStar pf pfStar hvw hpv hpw hvp hwv
      hpe1 hpe2 hpes1 hpes2 hpf1 hpf2 hpfs1 hpfs2 hee hff hef hfe hck2).ghostArrow sinkArrow =
        pf := by
  dsimp only [mkToeplitzCKFamily, sinkArrow]

end

/-- Universal property of the Jacobson presentation `T_K ≅ K⟨X, Y | XY = 1⟩`: any pair `(x, y)` in
a `K`-algebra `A` with `x * y = 1` determines a unique `K`-algebra homomorphism
`ToeplitzAlgebra K →ₐ[K] A` sending `XGen K ↦ x` and `YGen K ↦ y`. -/
noncomputable def mkJacobsonAlgHom {A : Type*} [Ring A] [Algebra K A]
    (x y : A) (hxy : x * y = 1) : ToeplitzAlgebra K →ₐ[K] A :=
  let pv := y * x
  let pw := 1 - y * x
  have hpv : pv * pv = pv := by
    dsimp [pv]; calc y * x * (y * x) = y * (x * y) * x := by simp only [mul_assoc]
    _ = y * x := by rw [hxy, mul_one]
  have hvw : pv + pw = 1 := by dsimp [pv, pw]; abel
  have hpw : pw * pw = pw := by
    dsimp [pw]; rw [sub_mul, one_mul, mul_sub, mul_one]
    change pv * pv = pv at hpv
    rw [hpv]; abel
  have hvp : pv * pw = 0 := by
    dsimp [pw]; rw [mul_sub, mul_one]; change pv * pv = pv at hpv; rw [hpv, sub_self]
  have hwv : pw * pv = 0 := by
    dsimp [pw]; rw [sub_mul, one_mul]; change pv * pv = pv at hpv; rw [hpv, sub_self]
  TauCeti.LeavittPathAlgebra.lift K <| mkToeplitzCKFamily pv pw (y * pv) (pv * x) (y * pw)
    (pw * x) hvw hpv hpw hvp hwv
    (by
      calc pv * (y * pv) = y * (x * y) * pv := by simp only [pv, mul_assoc]
      _ = y * pv := by rw [hxy, mul_one])
    (by rw [mul_assoc, hpv])
    (by rw [← mul_assoc, hpv])
    (by
      calc (pv * x) * pv = (y * x) * (x * y) * x := by simp only [pv, mul_assoc]
      _ = pv * x := by rw [hxy, mul_one])
    (by calc pv * (y * pw) = (y * (x * y)) * pw := by simp only [pv, mul_assoc]
      _ = y * pw := by rw [hxy, mul_one])
    (by rw [mul_assoc, hpw])
    (by rw [← mul_assoc, hpw])
    (by calc pw * x * pv = pw * ((x * y) * x) := by simp only [pv, mul_assoc]
      _ = pw * x := by rw [hxy, one_mul])
    (by calc pv * x * (y * pv) = pv * (x * y) * pv := by simp only [mul_assoc]
      _ = pv := by rw [hxy, mul_one, hpv])
    (by calc pw * x * (y * pw) = pw * (x * y) * pw := by simp only [mul_assoc]
      _ = pw := by rw [hxy, mul_one, hpw])
    (by calc pv * x * (y * pw) = pv * (x * y) * pw := by simp only [mul_assoc]
      _ = 0 := by rw [hxy, mul_one, hvp])
    (by calc pw * x * (y * pv) = pw * (x * y) * pv := by simp only [mul_assoc]
      _ = 0 := by rw [hxy, mul_one, hwv])
    (by
      calc pv = y * 1 * x := by rw [mul_one]
      _ = y * (pv + pw) * x := by rw [hvw]
      _ = y * (pv * pv + pw * pw) * x := by rw [hpv, hpw]
      _ = y * pv * (pv * x) + y * pw * (pw * x) := by
          rw [mul_add, add_mul]; simp only [mul_assoc])

@[simp] theorem mkJacobsonAlgHom_XGen {A : Type*} [Ring A] [Algebra K A]
    (x y : A) (hxy : x * y = 1) : mkJacobsonAlgHom K x y hxy (XGen K) = x := by
  rw [XGen_def, map_add, eStar_def, fStar_def, mkJacobsonAlgHom, lift_realArrow, lift_realArrow]
  change (y * x) * x + (1 - y * x) * x = x
  rw [← add_mul, add_sub_cancel, one_mul]

@[simp] theorem mkJacobsonAlgHom_YGen {A : Type*} [Ring A] [Algebra K A]
    (x y : A) (hxy : x * y = 1) : mkJacobsonAlgHom K x y hxy (YGen K) = y := by
  rw [YGen_def, map_add, eGen_def, fGen_def, mkJacobsonAlgHom, lift_ghostArrow, lift_ghostArrow]
  change y * (y * x) + y * (1 - y * x) = y
  rw [← mul_add, add_sub_cancel, mul_one]

variable {K} in
/-- Two `K`-algebra homomorphisms from `ToeplitzAlgebra K` agree iff they agree on `v, w, e,
e^*, f, f^*`. -/
theorem toeplitz_algHom_ext {A : Type*} [Ring A] [Algebra K A]
    {φ ψ : ToeplitzAlgebra K →ₐ[K] A}
    (hv : φ (vIdem K) = ψ (vIdem K)) (hw : φ (wIdem K) = ψ (wIdem K))
    (he : φ (eGen K) = ψ (eGen K)) (heStar : φ (eStar K) = ψ (eStar K))
    (hf : φ (fGen K) = ψ (fGen K)) (hfStar : φ (fStar K) = ψ (fStar K)) : φ = ψ := by
  refine algHom_ext (fun u ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_)
  · cases u <;> [exact hv; exact hw]
  · cases a <;> [exact heStar; exact hfStar]
  · cases a <;> [exact he; exact hf]

variable {K} in
/-- Two `K`-algebra homomorphisms from `ToeplitzAlgebra K` agree iff they agree on the Jacobson
generators `X` and `Y`. -/
theorem toeplitz_algHom_ext_XY {A : Type*} [Ring A] [Algebra K A]
    {φ ψ : ToeplitzAlgebra K →ₐ[K] A}
    (hX : φ (XGen K) = ψ (XGen K)) (hY : φ (YGen K) = ψ (YGen K)) : φ = ψ := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_XGen_YGen K)
  rintro _ (rfl | rfl) <;> assumption

end Generators

/-! ### 2. Paths ending at the sink `w`, matrix units `FMat`, and the finitary ideal `F` -/

section MatrixUnits

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [CommRing K]

/-- The `i`-th path ending at `w` (`0`-based: `αPath K 0 = w` and `αPath K (k + 1) = e^k f`,
corresponding to `α_{i+1}` in 1-based indexing). -/
noncomputable def αPath : ℕ → ToeplitzAlgebra K
  | 0 => wIdem K
  | k + 1 => eGen K ^ k * fGen K

/-- The formal reverse `α_i^*` (`0`-based: `αStarPath K 0 = w` and
`αStarPath K (k + 1) = f^* (e^*)^k`). -/
noncomputable def αStarPath : ℕ → ToeplitzAlgebra K
  | 0 => wIdem K
  | k + 1 => fStar K * eStar K ^ k

theorem αPath_zero : αPath K 0 = wIdem K := by rw [αPath]
theorem αPath_succ (k : ℕ) : αPath K (k + 1) = eGen K ^ k * fGen K := by rw [αPath]
theorem αStarPath_zero : αStarPath K 0 = wIdem K := by rw [αStarPath]
theorem αStarPath_succ (k : ℕ) : αStarPath K (k + 1) = fStar K * eStar K ^ k := by
  rw [αStarPath]

theorem eGen_pow_mul_vIdem (k : ℕ) :
    eGen K ^ k * vIdem K = vIdem K * eGen K ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc eGen K ^ (k + 1) * vIdem K
        = eGen K ^ k * (eGen K * vIdem K) := by rw [pow_succ, mul_assoc]
    _ = eGen K ^ k * eGen K := by rw [eGen_mul_vIdem]
    _ = eGen K ^ k * (vIdem K * eGen K) := by rw [vIdem_mul_eGen]
    _ = (eGen K ^ k * vIdem K) * eGen K := by rw [← mul_assoc]
    _ = vIdem K * eGen K ^ k * eGen K := by rw [ih]
    _ = vIdem K * eGen K ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

theorem eStar_pow_mul_vIdem (k : ℕ) :
    eStar K ^ k * vIdem K = vIdem K * eStar K ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc eStar K ^ (k + 1) * vIdem K
        = eStar K ^ k * (eStar K * vIdem K) := by rw [pow_succ, mul_assoc]
    _ = eStar K ^ k * eStar K := by rw [eStar_mul_vIdem]
    _ = eStar K ^ k * (vIdem K * eStar K) := by rw [vIdem_mul_eStar]
    _ = (eStar K ^ k * vIdem K) * eStar K := by rw [← mul_assoc]
    _ = vIdem K * eStar K ^ k * eStar K := by rw [ih]
    _ = vIdem K * eStar K ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

@[simp] theorem eGen_mul_αPath_succ (k : ℕ) :
    eGen K * αPath K (k + 1) = αPath K (k + 2) := by
  rw [αPath_succ, αPath_succ, ← mul_assoc, ← pow_succ']

@[simp] theorem αStarPath_succ_mul_eStar (k : ℕ) :
    αStarPath K (k + 1) * eStar K = αStarPath K (k + 2) := by
  rw [αStarPath_succ, αStarPath_succ, mul_assoc, ← pow_succ]

@[simp] theorem eGen_mul_αStarPath (j : ℕ) : eGen K * αStarPath K j = 0 := by
  cases j with
  | zero => rw [αStarPath_zero, eGen_mul_wIdem]
  | succ k => rw [αStarPath_succ, ← mul_assoc, eGen_mul_fStar, zero_mul]

@[simp] theorem αPath_mul_eStar (i : ℕ) : αPath K i * eStar K = 0 := by
  cases i with
  | zero => rw [αPath_zero, wIdem_mul_eStar]
  | succ k => rw [αPath_succ, mul_assoc, fGen_mul_eStar, mul_zero]

@[simp] theorem eStar_mul_αStarPath (j : ℕ) : eStar K * αStarPath K j = 0 := by
  cases j with
  | zero => rw [αStarPath_zero, eStar_mul_wIdem]
  | succ k => rw [αStarPath_succ, ← mul_assoc, eStar_mul_fStar, zero_mul]

@[simp] theorem αPath_mul_eGen (i : ℕ) : αPath K i * eGen K = 0 := by
  cases i with
  | zero => rw [αPath_zero, wIdem_mul_eGen]
  | succ k => rw [αPath_succ, mul_assoc, fGen_mul_eGen, mul_zero]

@[simp] theorem fStar_mul_αStarPath (j : ℕ) : fStar K * αStarPath K j = 0 := by
  cases j with
  | zero => rw [αStarPath_zero, fStar_mul_wIdem]
  | succ k => rw [αStarPath_succ, ← mul_assoc, fStar_mul_fStar, zero_mul]

@[simp] theorem αPath_mul_fGen (i : ℕ) : αPath K i * fGen K = 0 := by
  cases i with
  | zero => rw [αPath_zero, wIdem_mul_fGen]
  | succ k => rw [αPath_succ, mul_assoc, fGen_mul_fGen, mul_zero]

@[simp] theorem vIdem_mul_αStarPath (j : ℕ) : vIdem K * αStarPath K j = 0 := by
  cases j with
  | zero => rw [αStarPath_zero, vIdem_mul_wIdem]
  | succ k => rw [αStarPath_succ, ← mul_assoc, vIdem_mul_fStar, zero_mul]

@[simp] theorem αPath_mul_vIdem (i : ℕ) : αPath K i * vIdem K = 0 := by
  cases i with
  | zero => rw [αPath_zero, wIdem_mul_vIdem]
  | succ k => rw [αPath_succ, mul_assoc, fGen_mul_vIdem, mul_zero]

@[simp] theorem vIdem_mul_αPath (i : ℕ) :
    vIdem K * αPath K i = if i = 0 then 0 else αPath K i := by
  cases i with
  | zero => simp [αPath_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, αPath_succ]
    rw [← mul_assoc, ← eGen_pow_mul_vIdem, mul_assoc, vIdem_mul_fGen]

@[simp] theorem αStarPath_mul_vIdem (j : ℕ) :
    αStarPath K j * vIdem K = if j = 0 then 0 else αStarPath K j := by
  cases j with
  | zero => simp [αStarPath_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, αStarPath_succ]
    rw [mul_assoc, eStar_pow_mul_vIdem, ← mul_assoc, fStar_mul_vIdem]

@[simp] theorem eStar_pow_succ_mul_eGen_pow_succ (k : ℕ) :
    eStar K ^ (k + 1) * eGen K ^ (k + 1) = vIdem K := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc eStar K ^ (k + 2) * eGen K ^ (k + 2)
        = eStar K ^ (k + 1) * (eStar K * eGen K) * eGen K ^ (k + 1) := by
            rw [pow_succ (eStar K), pow_succ' (eGen K)]; simp only [mul_assoc]
    _ = eStar K ^ (k + 1) * (vIdem K * eGen K ^ (k + 1)) := by
            rw [eStar_mul_eGen, mul_assoc]
    _ = eStar K ^ (k + 1) * (eGen K ^ (k + 1) * vIdem K) := by
            rw [← eGen_pow_mul_vIdem]
    _ = vIdem K * vIdem K := by rw [← mul_assoc, ih]
    _ = vIdem K := vIdem_mul_self K

theorem eStar_pow_mul_eGen_pow {k : ℕ} (hk : 0 < k) :
    eStar K ^ k * eGen K ^ k = vIdem K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact eStar_pow_succ_mul_eGen_pow_succ K m

@[simp] theorem αStarPath_mul_αPath (j k : ℕ) :
    αStarPath K j * αPath K k = if j = k then wIdem K else 0 := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simp [αStarPath_zero, αPath_zero]
    | succ k =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte, αStarPath_zero, αPath_succ]
      induction k with
      | zero => simp
      | succ k _ =>
        rw [pow_succ', ← mul_assoc, ← mul_assoc, wIdem_mul_eGen, zero_mul, zero_mul]
  | succ j ih =>
    cases k with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, αStarPath_succ, αPath_zero]
      induction j with
      | zero => simp
      | succ j _ =>
        rw [pow_succ, mul_assoc, mul_assoc, eStar_mul_wIdem, mul_zero, mul_zero]
    | succ k =>
      cases j with
      | zero =>
        cases k with
        | zero => simp [αStarPath_succ, αPath_succ]
        | succ k =>
          simp only [Nat.reduceEqDiff, ↓reduceIte, αStarPath_succ, αPath_succ, pow_zero,
            mul_one, pow_succ', ← mul_assoc, fStar_mul_eGen, zero_mul]
      | succ j =>
        cases k with
        | zero =>
          simp only [Nat.reduceEqDiff, ↓reduceIte, αStarPath_succ, αPath_succ, pow_zero,
            one_mul, pow_succ, mul_assoc, eStar_mul_fGen, mul_zero]
        | succ k =>
          have hstep : αStarPath K (j + 2) * αPath K (k + 2) =
              αStarPath K (j + 1) * αPath K (k + 1) := by
            rw [αStarPath_succ, αPath_succ, αStarPath_succ, αPath_succ,
              pow_succ (eStar K), pow_succ' (eGen K)]
            calc
              fStar K * (eStar K ^ j * eStar K) * (eGen K * eGen K ^ k * fGen K)
                  = fStar K * eStar K ^ j * (eStar K * eGen K) * eGen K ^ k * fGen K := by
                      simp only [mul_assoc]
              _ = fStar K * eStar K ^ j * (vIdem K * eGen K ^ k) * fGen K := by
                      rw [eStar_mul_eGen]; simp only [mul_assoc]
              _ = fStar K * eStar K ^ j * (eGen K ^ k * vIdem K) * fGen K := by
                      rw [eGen_pow_mul_vIdem]
              _ = (fStar K * eStar K ^ j) * eGen K ^ k * (vIdem K * fGen K) := by
                      simp only [mul_assoc]
              _ = (fStar K * eStar K ^ j) * (eGen K ^ k * fGen K) := by
                      rw [vIdem_mul_fGen, mul_assoc]
          rw [hstep, ih (k + 1)]
          simp

/-- Concrete finitary matrix unit `F_{i,j} = α_i α_j^*` in `ToeplitzAlgebra K` (`0`-based
indices corresponding to `F_{i+1,j+1}` in 1-based notation, so `FMat K 0 0 = wIdem K`). -/
noncomputable def FMat (i j : ℕ) : ToeplitzAlgebra K := αPath K i * αStarPath K j

theorem FMat_def (i j : ℕ) : FMat K i j = αPath K i * αStarPath K j := by rw [FMat]

@[simp] theorem FMat_zero_zero : FMat K 0 0 = wIdem K := by
  rw [FMat_def, αPath_zero, αStarPath_zero, wIdem_mul_self]

@[simp] theorem FMat_one_one : FMat K 1 1 = fGen K * fStar K := by
  simp [FMat_def, αPath_succ, αStarPath_succ]

theorem FMat_zero_succ (k : ℕ) : FMat K 0 (k + 1) = fStar K * eStar K ^ k := by
  rw [FMat_def, αPath_zero, αStarPath_succ, ← mul_assoc, wIdem_mul_fStar]

theorem FMat_succ_zero (k : ℕ) : FMat K (k + 1) 0 = eGen K ^ k * fGen K := by
  rw [FMat_def, αPath_succ, αStarPath_zero, mul_assoc, fGen_mul_wIdem]

theorem FMat_succ_succ (j k : ℕ) :
    FMat K (j + 1) (k + 1) = eGen K ^ j * (fGen K * fStar K) * eStar K ^ k := by
  rw [FMat_def, αPath_succ, αStarPath_succ]; simp only [mul_assoc]

@[simp] theorem wIdem_mul_αPath (i : ℕ) :
    wIdem K * αPath K i = if i = 0 then wIdem K else 0 := by
  nth_rw 1 [← αStarPath_zero K]
  rw [αStarPath_mul_αPath]
  simp only [eq_comm]

@[simp] theorem αPath_mul_wIdem (i : ℕ) : αPath K i * wIdem K = αPath K i := by
  cases i with
  | zero => exact wIdem_mul_self K
  | succ k => rw [αPath_succ, mul_assoc, fGen_mul_wIdem]

@[simp] theorem wIdem_mul_αStarPath (i : ℕ) : wIdem K * αStarPath K i = αStarPath K i := by
  cases i with
  | zero => exact wIdem_mul_self K
  | succ k => rw [αStarPath_succ, ← mul_assoc, wIdem_mul_fStar]

@[simp] theorem αStarPath_mul_wIdem (j : ℕ) :
    αStarPath K j * wIdem K = if j = 0 then wIdem K else 0 := by
  nth_rw 1 [← αPath_zero K]
  rw [αStarPath_mul_αPath]

/-- Multiplication rule for matrix units (`lem:matrix-units`):
`F_{ij} F_{kl} = δ_{jk} F_{il}`. -/
@[simp] theorem FMat_mul_FMat (i j k l : ℕ) :
    FMat K i j * FMat K k l = if j = k then FMat K i l else 0 := by
  calc
    FMat K i j * FMat K k l = αPath K i * (αStarPath K j * αPath K k) * αStarPath K l := by
      rw [FMat_def, FMat_def]; simp only [mul_assoc]
    _ = αPath K i * (if j = k then wIdem K else 0) * αStarPath K l := by
      rw [αStarPath_mul_αPath]
    _ = if j = k then FMat K i l else 0 := by
      by_cases hjk : j = k
      · simp [hjk, FMat_def]
      · simp [hjk]

@[simp] theorem eGen_mul_FMat (i j : ℕ) :
    eGen K * FMat K i j = if i = 0 then 0 else FMat K (i + 1) j := by
  cases i with
  | zero => simp [FMat_def, αPath_zero]
  | succ k => simp [FMat_def, ← mul_assoc]

@[simp] theorem FMat_mul_eStar (i j : ℕ) :
    FMat K i j * eStar K = if j = 0 then 0 else FMat K i (j + 1) := by
  cases j with
  | zero => simp [FMat_def, αStarPath_zero]
  | succ k => simp [FMat_def, mul_assoc]

@[simp] theorem YGen_mul_FMat (i j : ℕ) : YGen K * FMat K i j = FMat K (i + 1) j := by
  cases i with
  | zero =>
    rw [FMat_def, αPath_zero, ← mul_assoc, YGen_mul_wIdem]
    simp [FMat_def, αPath_succ]
  | succ k =>
    rw [FMat_def, αPath_succ, ← mul_assoc, YGen_def, add_mul]
    have hkill : fGen K * (eGen K ^ k * fGen K) = 0 := by
      cases k with
      | zero => simp
      | succ m => rw [pow_succ', ← mul_assoc, ← mul_assoc, fGen_mul_eGen, zero_mul, zero_mul]
    rw [hkill, add_zero, ← mul_assoc, ← pow_succ', ← αPath_succ, ← FMat_def]

@[simp] theorem FMat_mul_XGen (i j : ℕ) : FMat K i j * XGen K = FMat K i (j + 1) := by
  cases j with
  | zero =>
    rw [FMat_def, αStarPath_zero, mul_assoc, wIdem_mul_XGen]
    simp [FMat_def, αStarPath_succ]
  | succ k =>
    rw [FMat_def, αStarPath_succ, mul_assoc, XGen_def, mul_add]
    have hkill : (fStar K * eStar K ^ k) * fStar K = 0 := by
      cases k with
      | zero => simp
      | succ m => rw [mul_assoc, pow_succ, mul_assoc, eStar_mul_fStar, mul_zero, mul_zero]
    rw [mul_assoc (fStar K), hkill, add_zero, ← mul_assoc (fStar K), mul_assoc (fStar K),
      ← pow_succ, ← αStarPath_succ, ← FMat_def]

@[simp] theorem FMat_mul_YGen (i j : ℕ) :
    FMat K i j * YGen K = if j = 0 then 0 else FMat K i (j - 1) := by
  cases j with
  | zero =>
    simp only [↓reduceIte, FMat_def, αStarPath_zero, mul_assoc, YGen_def, mul_add, wIdem_mul_eGen,
      wIdem_mul_fGen, add_zero, mul_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, FMat_def, αStarPath_succ, mul_assoc]
    have hmul : fStar K * (eStar K ^ k * YGen K) = αStarPath K k := by
      cases k with
      | zero =>
        rw [pow_zero, one_mul, YGen_def, mul_add, fStar_mul_eGen, fStar_mul_fGen, zero_add,
          αStarPath_zero]
      | succ m =>
        have hY : eStar K * YGen K = vIdem K := by
          rw [YGen_def, mul_add, eStar_mul_eGen, eStar_mul_fGen, add_zero]
        calc fStar K * (eStar K ^ (m + 1) * YGen K)
            = fStar K * (eStar K ^ m * (eStar K * YGen K)) := by rw [pow_succ, mul_assoc]
        _ = (fStar K * eStar K ^ m) * vIdem K := by rw [hY, ← mul_assoc]
        _ = αStarPath K (m + 1) * vIdem K := by rw [αStarPath_succ]
        _ = αStarPath K (m + 1) := by simp
    rw [hmul, ← FMat_def]

@[simp] theorem XGen_mul_FMat (i j : ℕ) :
    XGen K * FMat K i j = if i = 0 then 0 else FMat K (i - 1) j := by
  cases i with
  | zero =>
    simp only [↓reduceIte, FMat_def, αPath_zero, ← mul_assoc, XGen_def, add_mul, eStar_mul_wIdem,
      fStar_mul_wIdem, add_zero, zero_mul]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, FMat_def, αPath_succ, ← mul_assoc]
    have hmul : XGen K * eGen K ^ k * fGen K = αPath K k := by
      cases k with
      | zero =>
        rw [pow_zero, mul_one, XGen_def, add_mul, eStar_mul_fGen, fStar_mul_fGen, zero_add,
          αPath_zero]
      | succ m =>
        rw [XGen_def, add_mul, pow_succ', ← mul_assoc (fStar K), fStar_mul_eGen, zero_mul,
          add_zero, ← mul_assoc (eStar K), eStar_mul_eGen, mul_assoc, ← αPath_succ,
          vIdem_mul_αPath]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [hmul, ← FMat_def]

/-- The two-sided ideal `F = I(w)` of `ToeplitzAlgebra K` generated by the sink `w`. -/
noncomputable def FIdeal : TwoSidedIdeal (ToeplitzAlgebra K) := TwoSidedIdeal.span {wIdem K}

theorem FIdeal_def : FIdeal K = TwoSidedIdeal.span {wIdem K} := by rw [FIdeal]

/-- The `K`-submodule `F = span_K {FMat i j | i, j : ℕ}` inside `ToeplitzAlgebra K`. -/
noncomputable def FSubmodule : Submodule K (ToeplitzAlgebra K) :=
  Submodule.span K (Set.range fun p : ℕ × ℕ ↦ FMat K p.1 p.2)

theorem FSubmodule_def :
    FSubmodule K = Submodule.span K (Set.range fun p : ℕ × ℕ ↦ FMat K p.1 p.2) := by
  rw [FSubmodule]

theorem FMat_mem_FSubmodule (i j : ℕ) : FMat K i j ∈ FSubmodule K := by
  rw [FSubmodule_def]; exact Submodule.subset_span ⟨(i, j), rfl⟩

theorem wIdem_mem_FSubmodule : wIdem K ∈ FSubmodule K := by
  rw [← FMat_zero_zero K]; exact FMat_mem_FSubmodule K 0 0

private theorem generator_mul_FSubmodule_left :
    ∀ x ∈ FSubmodule K,
      (eGen K * x ∈ FSubmodule K) ∧ (eStar K * x ∈ FSubmodule K) ∧
      (fGen K * x ∈ FSubmodule K) ∧ (fStar K * x ∈ FSubmodule K) ∧
      (vIdem K * x ∈ FSubmodule K) ∧ (wIdem K * x ∈ FSubmodule K) := by
  intro x hx
  rw [FSubmodule_def] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eGen_mul_FMat]; split_ifs
      · exact Submodule.zero_mem _
      · exact FMat_mem_FSubmodule K _ _
    · have hmul : eStar K * αPath K i = if i ≤ 1 then 0 else αPath K (i - 1) := by
        cases i with
        | zero => simp [αPath_zero]
        | succ k =>
          cases k with
          | zero => simp [αPath_succ]
          | succ m =>
            simp only [show ¬(m + 1 + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
            calc eStar K * αPath K (m + 2)
                = (eStar K * eGen K) * (eGen K ^ m * fGen K) := by
                  rw [αPath_succ, pow_succ']; simp only [mul_assoc]
            _ = vIdem K * αPath K (m + 1) := by rw [eStar_mul_eGen, ← αPath_succ]
            _ = αPath K (m + 1) := by simp
      rw [FMat_def, ← mul_assoc, hmul]
      split_ifs
      · rw [zero_mul]; exact Submodule.zero_mem _
      · exact FMat_mem_FSubmodule K _ _
    · cases i with
      | zero =>
        rw [FMat_def, αPath_zero, ← mul_assoc, fGen_mul_wIdem]
        simpa [FMat_def, αPath_succ] using FMat_mem_FSubmodule K 1 j
      | succ k =>
        have h : fGen K * αPath K (k + 1) = 0 := by
          rw [αPath_succ, ← mul_assoc]
          cases k with
          | zero => simp
          | succ m => rw [pow_succ', ← mul_assoc, fGen_mul_eGen, zero_mul, zero_mul]
        rw [FMat_def, ← mul_assoc, h, zero_mul]; exact Submodule.zero_mem _
    · cases i with
      | zero => simp [FMat_def, αPath_zero]
      | succ k =>
        cases k with
        | zero =>
          have h : fStar K * FMat K 1 j = FMat K 0 j := by
            rw [FMat_def, αPath_succ, pow_zero, one_mul, ← mul_assoc, fStar_mul_fGen,
              ← αPath_zero, ← FMat_def]
          rw [h]; exact FMat_mem_FSubmodule K 0 j
        | succ m =>
          simp [FMat_def, αPath_succ, pow_succ', ← mul_assoc]
    · rw [FMat_def, ← mul_assoc, vIdem_mul_αPath]
      split_ifs
      · simp
      · exact FMat_mem_FSubmodule K i j
    · rw [FMat_def, ← mul_assoc, wIdem_mul_αPath]
      split_ifs
      · rw [← αPath_zero K, ← FMat_def]; exact FMat_mem_FSubmodule K 0 j
      · simp
  · simp
  · intro x y _ _ hx hy
    simp only [mul_add]
    exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2.1 hy.2.1,
      Submodule.add_mem _ hx.2.2.1 hy.2.2.1, Submodule.add_mem _ hx.2.2.2.1 hy.2.2.2.1,
      Submodule.add_mem _ hx.2.2.2.2.1 hy.2.2.2.2.1,
      Submodule.add_mem _ hx.2.2.2.2.2 hy.2.2.2.2.2⟩
  · intro c x _ hx
    simp only [mul_smul_comm]
    exact ⟨Submodule.smul_mem _ _ hx.1, Submodule.smul_mem _ _ hx.2.1,
      Submodule.smul_mem _ _ hx.2.2.1, Submodule.smul_mem _ _ hx.2.2.2.1,
      Submodule.smul_mem _ _ hx.2.2.2.2.1, Submodule.smul_mem _ _ hx.2.2.2.2.2⟩

private theorem generator_mul_FSubmodule_right :
    ∀ x ∈ FSubmodule K,
      (x * eGen K ∈ FSubmodule K) ∧ (x * eStar K ∈ FSubmodule K) ∧
      (x * fGen K ∈ FSubmodule K) ∧ (x * fStar K ∈ FSubmodule K) ∧
      (x * vIdem K ∈ FSubmodule K) ∧ (x * wIdem K ∈ FSubmodule K) := by
  intro x hx
  rw [FSubmodule_def] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmul : αStarPath K j * eGen K = if j ≤ 1 then 0 else αStarPath K (j - 1) := by
        cases j with
        | zero => simp [αStarPath_zero]
        | succ k =>
          cases k with
          | zero => simp [αStarPath_succ]
          | succ m =>
            simp only [show ¬(m + 1 + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
            calc αStarPath K (m + 2) * eGen K
                = (fStar K * eStar K ^ m) * (eStar K * eGen K) := by
                  rw [αStarPath_succ, pow_succ]; simp only [mul_assoc]
            _ = αStarPath K (m + 1) * vIdem K := by rw [eStar_mul_eGen, ← αStarPath_succ]
            _ = αStarPath K (m + 1) := by simp
      rw [FMat_def, mul_assoc, hmul]
      split_ifs
      · simp
      · exact FMat_mem_FSubmodule K _ _
    · rw [FMat_mul_eStar]; split_ifs
      · exact Submodule.zero_mem _
      · exact FMat_mem_FSubmodule K _ _
    · cases j with
      | zero => simp [FMat_def, αStarPath_zero]
      | succ k =>
        cases k with
        | zero =>
          have h : FMat K i 1 * fGen K = FMat K i 0 := by
            rw [FMat_def, αStarPath_succ, pow_zero, mul_one, mul_assoc, fStar_mul_fGen,
              ← αStarPath_zero, ← FMat_def]
          rw [h]; exact FMat_mem_FSubmodule K i 0
        | succ m =>
          simp [FMat_def, αStarPath_succ, pow_succ, mul_assoc]
    · cases j with
      | zero =>
        have h : FMat K i 0 * fStar K = FMat K i 1 := by
          rw [FMat_def, αStarPath_zero, mul_assoc, wIdem_mul_fStar, FMat_def K i 1,
            αStarPath_succ, pow_zero, mul_one]
        rw [h]; exact FMat_mem_FSubmodule K i 1
      | succ k =>
        have h : αStarPath K (k + 1) * fStar K = 0 := by
          rw [αStarPath_succ, mul_assoc]
          cases k with
          | zero => simp
          | succ m => rw [pow_succ, mul_assoc, eStar_mul_fStar, mul_zero, mul_zero]
        rw [FMat_def, mul_assoc, h, mul_zero]; exact Submodule.zero_mem _
    · rw [FMat_def, mul_assoc, αStarPath_mul_vIdem]
      split_ifs
      · simp
      · exact FMat_mem_FSubmodule K i j
    · rw [FMat_def, mul_assoc, αStarPath_mul_wIdem]
      split_ifs
      · rw [← αStarPath_zero K, ← FMat_def]; exact FMat_mem_FSubmodule K i 0
      · simp
  · simp
  · intro x y _ _ hx hy
    simp only [add_mul]
    exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2.1 hy.2.1,
      Submodule.add_mem _ hx.2.2.1 hy.2.2.1, Submodule.add_mem _ hx.2.2.2.1 hy.2.2.2.1,
      Submodule.add_mem _ hx.2.2.2.2.1 hy.2.2.2.2.1,
      Submodule.add_mem _ hx.2.2.2.2.2 hy.2.2.2.2.2⟩
  · intro c x _ hx
    simp only [smul_mul_assoc]
    exact ⟨Submodule.smul_mem _ _ hx.1, Submodule.smul_mem _ _ hx.2.1,
      Submodule.smul_mem _ _ hx.2.2.1, Submodule.smul_mem _ _ hx.2.2.2.1,
      Submodule.smul_mem _ _ hx.2.2.2.2.1, Submodule.smul_mem _ _ hx.2.2.2.2.2⟩

theorem mul_mem_FSubmodule_left (a : ToeplitzAlgebra K) {x : ToeplitzAlgebra K}
    (hx : x ∈ FSubmodule K) : a * x ∈ FSubmodule K := by
  have ha : a ∈ Algebra.adjoin K
      (Set.range (vertex K (E := ToeplitzVertex)) ∪
        (Set.range fun e : Σ u u' : ToeplitzVertex, u ⟶ u' ↦ realArrow K e.2.2) ∪
        (Set.range fun e : Σ u u' : ToeplitzVertex, u ⟶ u' ↦ ghostArrow K e.2.2)) := by
    rw [adjoin_generators K ToeplitzVertex]; trivial
  refine (Algebra.adjoin_induction (p := fun y _ ↦ ∀ z ∈ FSubmodule K, y * z ∈ FSubmodule K)
    ?_ ?_ ?_ ?_ ha) x hx
  · rintro g ((⟨u, rfl⟩ | ⟨⟨u, u', e⟩, rfl⟩) | ⟨⟨u, u', e⟩, rfl⟩) z hz
    · cases u
      · exact (generator_mul_FSubmodule_left K z hz).2.2.2.2.1
      · exact (generator_mul_FSubmodule_left K z hz).2.2.2.2.2
    · cases e
      · exact (generator_mul_FSubmodule_left K z hz).2.1
      · exact (generator_mul_FSubmodule_left K z hz).2.2.2.1
    · cases e
      · exact (generator_mul_FSubmodule_left K z hz).1
      · exact (generator_mul_FSubmodule_left K z hz).2.2.1
  · intro r z hz
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ r hz
  · intro a b _ _ ha' hb' z hz; rw [add_mul]; exact Submodule.add_mem _ (ha' z hz) (hb' z hz)
  · intro a b _ _ ha' hb' z hz; rw [mul_assoc]; exact ha' _ (hb' z hz)

theorem mul_mem_FSubmodule_right (b : ToeplitzAlgebra K) {x : ToeplitzAlgebra K}
    (hx : x ∈ FSubmodule K) : x * b ∈ FSubmodule K := by
  have hb : b ∈ Algebra.adjoin K
      (Set.range (vertex K (E := ToeplitzVertex)) ∪
        (Set.range fun e : Σ u u' : ToeplitzVertex, u ⟶ u' ↦ realArrow K e.2.2) ∪
        (Set.range fun e : Σ u u' : ToeplitzVertex, u ⟶ u' ↦ ghostArrow K e.2.2)) := by
    rw [adjoin_generators K ToeplitzVertex]; trivial
  refine (Algebra.adjoin_induction (p := fun y _ ↦ ∀ z ∈ FSubmodule K, z * y ∈ FSubmodule K)
    ?_ ?_ ?_ ?_ hb) x hx
  · rintro g ((⟨u, rfl⟩ | ⟨⟨u, u', e⟩, rfl⟩) | ⟨⟨u, u', e⟩, rfl⟩) z hz
    · cases u
      · exact (generator_mul_FSubmodule_right K z hz).2.2.2.2.1
      · exact (generator_mul_FSubmodule_right K z hz).2.2.2.2.2
    · cases e
      · exact (generator_mul_FSubmodule_right K z hz).2.1
      · exact (generator_mul_FSubmodule_right K z hz).2.2.2.1
    · cases e
      · exact (generator_mul_FSubmodule_right K z hz).1
      · exact (generator_mul_FSubmodule_right K z hz).2.2.1
  · intro r z hz
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact Submodule.smul_mem _ r hz
  · intro a b _ _ ha' hb' z hz; rw [mul_add]; exact Submodule.add_mem _ (ha' z hz) (hb' z hz)
  · intro a b _ _ ha' hb' z hz; rw [← mul_assoc]; exact hb' _ (ha' z hz)

/-- The finitary ideal `F` coincides with the two-sided ideal `I(w)` (`lem:matrix-units`). -/
@[simp] theorem mem_FIdeal_iff_mem_FSubmodule {x : ToeplitzAlgebra K} :
    x ∈ FIdeal K ↔ x ∈ FSubmodule K := by
  constructor
  · intro hx
    let J : TwoSidedIdeal (ToeplitzAlgebra K) := TwoSidedIdeal.mk' (FSubmodule K)
      (Submodule.zero_mem _) (Submodule.add_mem _) (Submodule.neg_mem _)
      (fun {a _} hy ↦ mul_mem_FSubmodule_left K a hy)
      (fun {_ b} hx' ↦ mul_mem_FSubmodule_right K b hx')
    have hle : FIdeal K ≤ J := by
      rw [FIdeal_def, TwoSidedIdeal.span_le]
      rintro y rfl
      exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr (wIdem_mem_FSubmodule K)
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (hle hx)
  · intro hx
    rw [FSubmodule_def] at hx
    refine Submodule.span_induction ?_ (TwoSidedIdeal.zero_mem _)
      (fun _ _ _ _ ha hb ↦ TwoSidedIdeal.add_mem _ ha hb) (fun r x _ hx' ↦ ?_) hx
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      dsimp only
      rw [FMat_def, ← αPath_mul_wIdem K i]
      refine TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ ?_)
      rw [FIdeal_def]
      exact TwoSidedIdeal.subset_span rfl
    · rw [Algebra.smul_def]
      exact TwoSidedIdeal.mul_mem_left _ _ _ hx'

/-- `F` as a non-unital `K`-subalgebra of `ToeplitzAlgebra K`. -/
noncomputable def FNonUnitalAlg : NonUnitalSubalgebra K (ToeplitzAlgebra K) where
  __ := FSubmodule K
  mul_mem' {_ _} _hx hy := mul_mem_FSubmodule_left K _ hy

@[simp] theorem mem_FNonUnitalAlg_iff {x : ToeplitzAlgebra K} :
    x ∈ FNonUnitalAlg K ↔ x ∈ FSubmodule K := Iff.rfl

/-- `F` as a `K`-Lie ideal of `ToeplitzAlgebra K` under the ring commutator bracket. -/
noncomputable def FLieIdeal : LieIdeal K (ToeplitzAlgebra K) where
  __ := FSubmodule K
  lie_mem := fun {a _} hy ↦ by
    change a * _ - _ * a ∈ FSubmodule K
    exact Submodule.sub_mem _ (mul_mem_FSubmodule_left K a hy)
      (mul_mem_FSubmodule_right K a hy)

@[simp] theorem mem_FLieIdeal_iff {x : ToeplitzAlgebra K} :
    x ∈ FLieIdeal K ↔ x ∈ FSubmodule K := Iff.rfl

@[simp] theorem FLieIdeal_toSubmodule :
    (FLieIdeal K).toSubmodule = FSubmodule K := by
  rw [FLieIdeal]

end MatrixUnits

end Papers.arxiv_2609_04745
